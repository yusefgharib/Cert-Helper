"""
Script to extract learning path links from a Microsoft Learn course page.
Uses the Microsoft Learn Catalog API.
"""

import os
import re
import html
import time
import random
import argparse
import asyncio
import email.utils
import datetime
from dataclasses import dataclass
from typing import Optional
import requests
from bs4 import BeautifulSoup
from urllib.parse import parse_qs, quote, urljoin, urlparse
from playwright.async_api import async_playwright


# =============================================================================
# Constants
# =============================================================================

DEFAULT_COURSE_URL = "https://learn.microsoft.com/en-us/training/courses/ai-103t00"
DEFAULT_LEARNING_PATH_URL = "https://learn.microsoft.com/en-us/training/paths/develop-generative-ai-apps"
DEFAULT_MODULE_URL = "https://learn.microsoft.com/en-us/training/modules/prepare-azure-ai-development"
CATALOG_API_URL = "https://learn.microsoft.com/api/catalog/"
OUTPUT_BASE_DIR = "output"
REQUEST_TIMEOUT = 30
CATALOG_TIMEOUT = 60

# Microsoft Learn technical documentation (as opposed to Training content).
# Every documentation set hosts a toc.json at its root, and the site can
# render the whole set to a single PDF on demand via the /pdf endpoint.
LEARN_HOST = "learn.microsoft.com"
DOCS_DIRECTORY_URL = f"https://{LEARN_HOST}/en-us/docs/"
DEFAULT_DOCS_PRODUCT_URL = f"https://{LEARN_HOST}/en-us/entra/"
PDF_ENDPOINT_URL = f"https://{LEARN_HOST}/pdf?url="
TOC_FILENAME = "toc.json"
DOWNLOAD_CHUNK_SIZE = 1024 * 1024
PDF_DOWNLOAD_DELAY = 2.0  # seconds to pause between PDF downloads
PDF_TIMEOUT = 300  # /pdf renders large doc sets server-side; give it time

DEFAULT_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36"
    )
}

# "Exercise - " pages only contain a link to launch an external sandbox, so
# there's no real content to capture. Knowledge checks / module assessments
# DO contain real quiz content (questions + choices) and are kept.
PAGE_TITLE_IGNORE = ("Exercise - ",)

HTML_STYLES = """
    body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; max-width: 900px; margin: 0 auto; padding: 20px; line-height: 1.6; }
    h1 { color: #0078d4; border-bottom: 2px solid #0078d4; padding-bottom: 10px; }
    h2 { color: #333; border-bottom: 1px solid #ddd; padding-bottom: 8px; margin-top: 0px; margin-bottom: 0px; }
    .section { margin-bottom: 40px; }
    .section-header { background: #f5f5f5; padding: 15px; border-radius: 5px; margin-bottom: 20px; }
    .section-header a { color: #0078d4; text-decoration: none; }
    .section-header a:hover { text-decoration: underline; }
    img { max-width: 100%; height: auto; }
    pre { background: #f4f4f4; padding: 15px; overflow-x: auto; border-radius: 5px; }
    code { background: #f4f4f4; padding: 2px 5px; border-radius: 3px; }
    table { border-collapse: collapse; width: 100%; margin: 15px 0; }
    th, td { border: 1px solid #ddd; padding: 8px; text-align: left; }
    th { background: #f5f5f5; }
    .NOTE, .TIP, .IMPORTANT { padding: 12px 15px; margin: 15px 0; border-radius: 5px; border-left: 4px solid; }
    .IMPORTANT { background-color: #e7f3ff; border-color: #0078d4; }
    .IMPORTANT > p:first-child { font-weight: bold; color: #0078d4; margin-top: 0; }
    .TIP { background-color: #e8f5e9; border-color: #4caf50; }
    .TIP > p:first-child { font-weight: bold; color: #2e7d32; margin-top: 0; }
    .NOTE { background-color: #f3e5f5; border-color: #9c27b0; }
    .NOTE > p:first-child { font-weight: bold; color: #7b1fa2; margin-top: 0; }
    #quiz-title { color: #333; margin-top: 20px; }
    .quiz-question { margin: 20px 0; padding: 15px; background: #f9f9f9; border-radius: 5px; }
    .quiz-question-title p { font-weight: bold; margin: 4px 0 10px; }
    .quiz-choice { display: block; padding: 4px 0; }
    .quiz-choice input { margin-right: 8px; }
"""


# =============================================================================
# URL Helpers
# =============================================================================


def is_course_url(url: str) -> bool:
    """Check if a URL is a Microsoft Learn course URL."""
    return "/courses/" in url


def is_learning_path_url(url: str) -> bool:
    """Check if a URL is a Microsoft Learn learning path URL."""
    return "/paths/" in url


def is_module_url(url: str) -> bool:
    """Check if a URL is a Microsoft Learn module URL."""
    return "/modules/" in url


def is_docs_directory_url(url: str) -> bool:
    """Check if a URL is the Microsoft Learn docs product directory page."""
    parsed = urlparse(url)
    return parsed.netloc == LEARN_HOST and parsed.path.rstrip("/").endswith("/docs")


def is_docs_product_url(url: str) -> bool:
    """Check if a URL is a Microsoft Learn documentation product URL,
    e.g. https://learn.microsoft.com/en-us/entra/."""
    parsed = urlparse(url)
    if parsed.netloc != LEARN_HOST:
        return False
    segments = [s for s in parsed.path.split("/") if s]
    if len(segments) < 2:
        return False
    locale, product = segments[0], segments[1]
    is_locale = re.fullmatch(r"[a-z]{2}(?:-[a-z]{2})?", locale)
    # "docs" is the product directory itself; "training" content is handled
    # by the course/learning path/module processors above.
    return bool(is_locale) and product not in ("docs", "training")


def clean_url(url: str) -> str:
    """Remove query parameters from a URL."""
    parsed = urlparse(url)
    return f"{parsed.scheme}://{parsed.netloc}{parsed.path}"


def sanitize_name(name: str, max_length: int = 80) -> str:
    """Sanitize a string to be a valid file or directory name."""
    # Replace invalid characters with underscore
    name = re.sub(r'[<>:"/\\|?*]', "_", name)
    # Remove leading/trailing spaces and dots
    name = name.strip(" .")
    # Limit length (Windows caps a full path at 260 characters by default)
    return name[:max_length]


# =============================================================================
# Data Classes
# =============================================================================


@dataclass
class PageContent:
    """Represents extracted content from a web page."""

    title: str
    content: str
    url: str


# =============================================================================
# HTTP Client
# =============================================================================


class HttpClient:
    """HTTP client for making requests with consistent configuration.

    Automatically retries rate-limited (429) and transient server errors
    (503/504) plus connection failures, honoring the Retry-After header
    when present and using exponential backoff with jitter otherwise.
    Requests are also throttled to a minimum interval to avoid tripping
    rate limits in the first place.
    """

    RETRYABLE_STATUSES = {429, 503, 504}
    MAX_RETRIES = 5
    BACKOFF_BASE = 1.5  # seconds; doubled per attempt, with jitter
    MAX_BACKOFF = 120.0
    MAX_RETRY_AFTER = 300.0  # never sleep longer than this on Retry-After
    MIN_REQUEST_INTERVAL = 0.25  # seconds between any two requests

    def __init__(
        self,
        headers: Optional[dict] = None,
        timeout: int = REQUEST_TIMEOUT,
        max_retries: int = MAX_RETRIES,
        min_interval: float = MIN_REQUEST_INTERVAL,
    ):
        self.headers = headers or DEFAULT_HEADERS
        self.timeout = timeout
        self.max_retries = max_retries
        self.min_interval = min_interval
        self.session = requests.Session()
        self._last_request_time = 0.0

    def get(self, url: str, **kwargs) -> requests.Response:
        """Make a GET request, retrying on rate limits and transient errors."""
        request_headers = kwargs.pop("headers", self.headers)
        request_timeout = kwargs.pop("timeout", self.timeout)

        last_exc: Optional[requests.RequestException] = None
        for attempt in range(self.max_retries + 1):
            self._throttle()
            try:
                response = self.session.get(
                    url, headers=request_headers, timeout=request_timeout, **kwargs
                )
            except (requests.ConnectionError, requests.Timeout) as e:
                last_exc = e
                if attempt == self.max_retries:
                    break
                delay = self._backoff_delay(attempt)
                print(
                    f"    [retry {attempt + 1}/{self.max_retries}] "
                    f"{type(e).__name__} for {url} -- waiting {delay:.1f}s"
                )
                time.sleep(delay)
                continue

            if (
                response.status_code in self.RETRYABLE_STATUSES
                and attempt < self.max_retries
            ):
                delay = self._retry_after_delay(response) or self._backoff_delay(attempt)
                print(
                    f"    [retry {attempt + 1}/{self.max_retries}] HTTP "
                    f"{response.status_code} from {url} -- waiting {delay:.1f}s"
                )
                response.close()
                time.sleep(delay)
                continue
            return response

        assert last_exc is not None
        raise last_exc

    def _throttle(self) -> None:
        """Enforce a minimum interval between requests."""
        if self.min_interval > 0:
            wait = self.min_interval - (time.monotonic() - self._last_request_time)
            if wait > 0:
                time.sleep(wait)
        self._last_request_time = time.monotonic()

    def _backoff_delay(self, attempt: int) -> float:
        """Exponential backoff with jitter."""
        delay = self.BACKOFF_BASE * (2**attempt) + random.uniform(0, 1)
        return min(delay, self.MAX_BACKOFF)

    @classmethod
    def _retry_after_delay(cls, response: requests.Response) -> Optional[float]:
        """Parse a Retry-After header (seconds or HTTP-date), if present."""
        value = response.headers.get("Retry-After")
        if not value:
            return None
        try:
            return min(float(value), cls.MAX_RETRY_AFTER)
        except ValueError:
            pass
        try:
            retry_at = email.utils.parsedate_to_datetime(value)
            now = datetime.datetime.now(datetime.timezone.utc)
            return min(max((retry_at - now).total_seconds(), 0.0), cls.MAX_RETRY_AFTER)
        except (ValueError, TypeError):
            return None


# =============================================================================
# Catalog Service
# =============================================================================


class CatalogService:
    """Service for interacting with the Microsoft Learn Catalog API."""

    def __init__(self, http_client: Optional[HttpClient] = None):
        self.http_client = http_client or HttpClient(timeout=CATALOG_TIMEOUT)
        self._catalog: Optional[dict] = None

    def fetch(self) -> Optional[dict]:
        """Fetch the Microsoft Learn Catalog API."""
        try:
            response = self.http_client.get(CATALOG_API_URL)
            response.raise_for_status()
            self._catalog = response.json()
            return self._catalog
        except requests.RequestException as e:
            print(f"Error fetching catalog: {e}")
            return None

    @property
    def catalog(self) -> Optional[dict]:
        """Get the cached catalog, fetching if necessary."""
        if self._catalog is None:
            self._catalog = self.fetch()
        return self._catalog

    def get_course(self, course_url: str) -> Optional[dict]:
        """Find a course's catalog entry by its URL."""
        catalog = self.catalog
        if not catalog:
            return None

        course_id = self._extract_id_from_url(course_url)
        target_course = self._find_course_by_id(course_id, catalog.get("courses", []))

        if not target_course:
            print(f"Course '{course_id}' not found in catalog.")

        return target_course

    def learning_paths_for_course(self, course: dict) -> list[str]:
        """Extract all learning path URLs for a given course catalog entry."""
        catalog = self.catalog
        if not catalog:
            return []

        study_guide = course.get("study_guide", [])
        learning_path_uids = [
            item["uid"] for item in study_guide if item.get("type") == "learningPath"
        ]

        lp_lookup = {
            lp.get("uid"): lp.get("url") for lp in catalog.get("learningPaths", [])
        }

        path_urls = []
        for uid in learning_path_uids:
            url = lp_lookup.get(uid)
            if url:
                path_urls.append(self._clean_url(url))

        return path_urls

    def get_course_learning_paths(self, course_url: str) -> list[str]:
        """Extract all learning path URLs for a given course."""
        target_course = self.get_course(course_url)
        if not target_course:
            return []

        return self.learning_paths_for_course(target_course)

    def get_learning_path_modules(self, path_url: str) -> list[str]:
        """Get all module URLs for a learning path."""
        catalog = self.catalog
        if not catalog:
            return []

        path_name = self._extract_id_from_url(path_url)
        target_lp = self._find_learning_path_by_name(
            path_name, catalog.get("learningPaths", [])
        )

        if not target_lp:
            return []

        module_uids = target_lp.get("modules", [])
        module_lookup = {
            mod.get("uid"): mod.get("url") for mod in catalog.get("modules", [])
        }

        module_urls = []
        for uid in module_uids:
            url = module_lookup.get(uid)
            if url:
                module_urls.append(self._clean_url(url))

        return module_urls

    @staticmethod
    def _extract_id_from_url(url: str) -> str:
        """Extract the ID from a URL."""
        return url.rstrip("/").split("/")[-1]

    @staticmethod
    def _clean_url(url: str) -> str:
        """Remove query parameters from URL."""
        return clean_url(url)

    @staticmethod
    def _find_course_by_id(course_id: str, courses: list[dict]) -> Optional[dict]:
        """Find a course by its ID (exact uid match, falling back to a
        case-insensitive partial match if no exact match exists)."""
        course_id_lower = course_id.lower()
        exact_uid = f"course.{course_id_lower}"
        for course in courses:
            if course.get("uid", "").lower() == exact_uid:
                return course
        for course in courses:
            uid = course.get("uid", "")
            if course_id_lower in uid.lower():
                return course
        return None

    @staticmethod
    def _find_learning_path_by_name(
        path_name: str, learning_paths: list[dict]
    ) -> Optional[dict]:
        """Find a learning path by its name in the URL."""
        for lp in learning_paths:
            lp_url = lp.get("url", "")
            if path_name in lp_url:
                return lp
        return None


# =============================================================================
# Content Service
# =============================================================================


class ContentService:
    """Service for fetching and processing web page content."""

    def __init__(self, http_client: Optional[HttpClient] = None):
        self.http_client = http_client or HttpClient()

    def fetch_page(self, url: str) -> PageContent:
        """Fetch and extract main content from a web page."""
        try:
            response = self.http_client.get(url)
            response.raise_for_status()

            soup = BeautifulSoup(response.content, "html.parser")
            title = self._extract_title(soup)
            content = self._extract_content(soup, url)

            return PageContent(title=title, content=content, url=url)

        except requests.RequestException as e:
            print(f"Error fetching {url}: {e}")
            return PageContent(
                title="Error", content=f"<p>Error loading content: {e}</p>", url=url
            )

    def fetch_unit_links(self, module_url: str) -> list[str]:
        """Fetch all unit links from a module URL."""
        try:
            response = self.http_client.get(module_url)
            response.raise_for_status()

            soup = BeautifulSoup(response.content, "html.parser")
            matching_links = set()

            for link in soup.find_all("a", href=True):
                href = link["href"]
                full_url = urljoin(module_url, href)
                parsed = urlparse(full_url)
                link_url = f"{parsed.scheme}://{parsed.netloc}{parsed.path}"

                if link_url.startswith(module_url) and link_url != module_url:
                    matching_links.add(link_url)

            return sorted(matching_links, key=self._extract_sort_key)

        except requests.RequestException as e:
            print(f"Error fetching units from {module_url}: {e}")
            return []

    @staticmethod
    def _extract_title(soup: BeautifulSoup) -> str:
        """Extract the page title from the h1 tag."""
        title_tag = soup.find("h1")
        return title_tag.get_text(strip=True) if title_tag else "Untitled"

    @staticmethod
    def _extract_content(soup: BeautifulSoup, base_url: str) -> str:
        """Extract and clean the main content from the page."""
        content_div = (
            soup.find("article")
            or soup.find("main")
            or soup.find("div", class_="content")
        )

        if not content_div:
            return f"<p>Could not extract content from {base_url}</p>"

        ContentService._clean_unwanted_elements(content_div)
        ContentService._reveal_quiz_content(content_div)
        ContentService._fix_image_urls(content_div, base_url)

        return str(content_div)

    @staticmethod
    def _clean_unwanted_elements(content_div) -> None:
        """Remove navigation and UI elements from content."""
        # Remove navigation elements
        for nav in content_div.find_all(["nav", "aside", "footer"]):
            nav.decompose()

        # Remove specific elements by class
        selectors_to_remove = [
            ".font-size-sm.margin-top-md.display-none-print",
            ".button.button-clear.button-primary.button-sm.inner-focus",
        ]
        for selector in selectors_to_remove:
            for elem in content_div.select(selector):
                elem.decompose()

        # Remove elements with background-color-body class
        for elem in content_div.find_all(
            class_=lambda x: x and "background-color-body" in x
        ):
            elem.decompose()

        # Remove <div> elements with xp-tag class (position tags)
        for elem in content_div.find_all("div", class_="xp-tag"):
            elem.decompose()

        # Remove <ul> elements with metadata page-metadata class
        for elem in content_div.find_all("ul", class_="metadata page-metadata"):
            elem.decompose()

        # Remove <div> elements with embeddedvideo class
        for elem in content_div.find_all("div", class_="embeddedvideo"):
            elem.decompose()

        # Remove <div> elements with CAUTION class
        for elem in content_div.find_all("div", class_="CAUTION"):
            elem.decompose()

        # Remove video pivot elements
        for elem in content_div.find_all("div", class_="zone has-pivot", attrs={"data-pivot": "video"}):
            elem.decompose()

    @staticmethod
    def _reveal_quiz_content(content_div) -> None:
        """Un-hide knowledge check / module assessment quizzes.

        Microsoft Learn ships the quiz title and questions in the static
        HTML but marks them `hidden`/`aria-hidden` and reveals them with
        JavaScript once the page loads. Since we only capture the raw HTML,
        strip those attributes on the quiz container itself so the
        questions and answer choices actually show up in the output.
        """
        for quiz_elem in (
            content_div.find(id="quiz-title"),
            content_div.find("form", class_="quiz-form"),
        ):
            if quiz_elem:
                quiz_elem.attrs.pop("hidden", None)
                quiz_elem.attrs.pop("aria-hidden", None)

    @staticmethod
    def _fix_image_urls(content_div, base_url: str) -> None:
        """Convert relative image URLs to absolute."""
        for img in content_div.find_all("img"):
            src = img.get("src")
            if src:
                img["src"] = urljoin(base_url, src)

            srcset = img.get("srcset")
            if srcset:
                new_srcset = []
                for item in srcset.split(","):
                    parts = item.strip().split(" ")
                    if parts:
                        parts[0] = urljoin(base_url, parts[0])
                        new_srcset.append(" ".join(parts))
                img["srcset"] = ", ".join(new_srcset)

    @staticmethod
    def _extract_sort_key(url: str) -> int | float:
        """Extract numeric prefix from URL path for sorting."""
        match = re.search(r"/([^/]+)$", url)
        if match:
            segment = match.group(1)
            num_match = re.match(r"^(\d+)", segment)
            if num_match:
                return int(num_match.group(1))
        return float("inf")


# =============================================================================
# HTML Generator
# =============================================================================


class HtmlGenerator:
    """Generator for creating combined HTML documents."""

    def __init__(self, content_service: Optional[ContentService] = None):
        self.content_service = content_service or ContentService()

    def generate_module_html(
        self,
        module_data: PageContent,
        unit_links: list[str],
        output_dir: str,
        numbered_prefix: str,
    ) -> Optional[str]:
        """Generate a combined HTML file with all unit contents.

        Returns None (after printing a warning) if the file can't be
        written, e.g. because the full path exceeds Windows' 260-character
        MAX_PATH limit for deeply nested course/path/module directories --
        without this, that OSError would propagate uncaught and abort the
        whole run, silently dropping every module still to be processed.
        """
        safe_title = self._sanitize_filename(module_data.title)

        html_filename = f"{numbered_prefix}-{safe_title}.html"
        output_file = os.path.join(output_dir, html_filename)

        html_content = self._build_html(module_data, unit_links)

        try:
            with open(output_file, "w", encoding="utf-8") as f:
                f.write(html_content)
        except OSError as e:
            print(f"      Warning: Failed to write {output_file}: {e}")
            return None

        return output_file

    def _build_html(self, module_data: PageContent, unit_links: list[str]) -> str:
        """Build the complete HTML document."""
        sections = []
        index = 1
        for link in unit_links:
            page_data = self.content_service.fetch_page(link)
            if page_data.title.startswith(PAGE_TITLE_IGNORE):
                continue
            sections.append(self._build_section(index, page_data))
            index += 1

        return self._build_document(module_data.title, sections)

    def _build_section(self, index: int, page_data: PageContent) -> str:
        """Build a single section HTML."""
        safe_title = html.escape(page_data.title)
        safe_url = html.escape(page_data.url)
        return f"""
    <div class="section">
        <div class="section-header">
            <h2>{index}. {safe_title}</h2>
            <a href="{safe_url}">{safe_url}</a>
        </div>
        <div class="content">{page_data.content}</div>
    </div>"""

    def _build_document(self, title: str, sections: list[str]) -> str:
        """Build the complete HTML document structure."""
        sections_html = "\n".join(sections)
        safe_title = html.escape(title)

        return f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{safe_title}</title>
    <style>{HTML_STYLES}</style>
</head>
<body>
    <h1>{safe_title}</h1>
{sections_html}
</body>
</html>"""

    @staticmethod
    def _sanitize_filename(name: str) -> str:
        """Sanitize a string to be a valid filename."""
        # (kept short since this is combined with a course and learning path
        # directory name, and Windows caps a full path at 260 characters)
        return sanitize_name(name)


# =============================================================================
# PDF Generator
# =============================================================================


class PdfGenerator:
    """Generator for converting HTML files to PDF."""

    PDF_MARGIN = {"top": "20px", "right": "20px", "bottom": "20px", "left": "20px"}

    @staticmethod
    async def _convert_all(html_files: list[str]) -> dict[str, Optional[str]]:
        """Convert multiple HTML files to PDF, reusing a single browser."""
        results: dict[str, Optional[str]] = {}

        async with async_playwright() as p:
            browser = await p.chromium.launch()

            for html_file in html_files:
                pdf_file = html_file.replace(".html", ".pdf")
                # A fresh page per file avoids navigation-state issues from
                # reusing one page across many sequential file:// loads,
                # while still only paying the Chromium launch cost once.
                page = await browser.new_page()
                try:
                    html_path = os.path.abspath(html_file)
                    await page.goto(f"file:///{html_path}")
                    await page.wait_for_load_state("networkidle")
                    await page.pdf(
                        path=pdf_file,
                        format="A4",
                        margin=PdfGenerator.PDF_MARGIN,
                        print_background=True,
                    )
                    results[html_file] = pdf_file
                except Exception as e:
                    print(f"      Warning: Failed to generate PDF for {html_file}: {e}")
                    results[html_file] = None
                finally:
                    await page.close()

            await browser.close()

        return results

    def generate_batch(self, html_files: list[str]) -> dict[str, Optional[str]]:
        """Generate PDFs for multiple HTML files, handling errors gracefully."""
        if not html_files:
            return {}
        try:
            return asyncio.run(self._convert_all(html_files))
        except Exception as e:
            print(f"      Warning: Failed to generate PDFs: {e}")
            return {html_file: None for html_file in html_files}


# =============================================================================
# Docs Downloader
# =============================================================================


class DocsDownloader:
    """Downloads the official PDF for every documentation set under a
    Microsoft Learn product, e.g. https://learn.microsoft.com/en-us/entra/.

    Each documentation set ("doc set") hosts a toc.json at its root, and the
    site renders the entire set to a single PDF on demand:

        https://learn.microsoft.com/pdf?url=<url-encoded toc.json URL>

    So downloading a whole product only requires discovering every toc.json
    beneath it. Doc sets are found by crawling the product's hub pages (all
    server-rendered), collecting every link under the product path, and
    probing each ancestor directory for a toc.json.

    Versioned doc sets (e.g. PowerShell scripting with its 7.x / 5.1
    versions) additionally require a "?view=<moniker>" parameter on the
    toc.json URL. The versions are declared on every page via <meta> tags,
    harvested during the crawl, and each version is registered as its own
    doc set, producing e.g. "scripting (powershell-7.6).pdf".

    Some products are entered through "resources"-style hub pages whose
    links point at sibling directories rather than children (e.g.
    /windows/resources/ links to /windows/deployment/), so a crawl scoped
    to the hub itself finds nothing. When that happens, discovery retries
    once from the product root (/windows/) before giving up.

    Article URLs (e.g. /troubleshoot/entra/welcome-entra) work too:
    nothing crawls beneath a single content page, but the page's <meta>
    tags declare the doc set it belongs to — even when that set's root
    sits above the article — and discovery scopes to that set directly.
    """

    def __init__(self, http_client: Optional[HttpClient] = None):
        self.http_client = http_client or HttpClient()
        self._toc_cache: dict[str, bool] = {}

    def process_product(
        self, product_url: str, output_base: str = OUTPUT_BASE_DIR
    ) -> list[str]:
        """Discover and download all documentation PDFs for a product."""
        product_url = self._normalize_index_url(product_url)

        print(f"\nFetching documentation for: {product_url}")
        print("=" * 80)

        doc_sets = self.discover_doc_sets(product_url)
        # Titles name the output folder; the page the user pointed at is
        # the best source (an article's h1 describes its doc set far
        # better than a redirecting hub would), so remember it for when
        # discovery has to fall back to a broader page below.
        title_url = product_url

        # An article URL (e.g. /troubleshoot/entra/welcome-entra) is a
        # single content page, not a hub: nothing to crawl beneath it, so
        # discovery comes up empty even though the page belongs to a doc
        # set. Pages declare that doc set in their <meta> tags — and its
        # root may sit *above* the given URL — so use it directly.
        if not doc_sets:
            page = self._fetch_page_meta(product_url)
            if page is not None:
                belonging = self._doc_set_of_page(*page)
                if belonging:
                    root_url = belonging[0][0].split("?view=")[0]
                    print(
                        f"\nNo documentation sets found under {product_url};"
                        f"\nthe page belongs to the documentation set rooted"
                        f" at {root_url}"
                    )
                    product_url = root_url
                    doc_sets = dict(belonging)

        # A hub page like /windows/resources/ links to sibling sections
        # (e.g. /windows/deployment/) rather than to pages beneath itself,
        # so a crawl scoped to it comes up empty even though the product
        # has documentation. Retry once from the product root, where those
        # sibling links are back in scope.
        if not doc_sets:
            product_root = self._product_root_url(product_url)
            if product_root != product_url:
                print(
                    f"\nNo documentation sets found under {product_url};"
                    f"\nretrying from the product root: {product_root}"
                )
                product_url = product_root
                title_url = product_root
                doc_sets = self.discover_doc_sets(product_url)

        if not doc_sets:
            print("\nNo documentation sets found under this product.")
            return []

        title = self._fetch_page_title(title_url)
        output_dir = os.path.join(output_base, sanitize_name(title))
        os.makedirs(output_dir, exist_ok=True)

        print(f"\n  Product: {title}")
        print(f"  Output directory: {output_dir}/")

        print(f"\nFound {len(doc_sets)} documentation set(s):")
        for i, root_url in enumerate(sorted(doc_sets), 1):
            print(f"  {i}. {root_url}")

        print(f"\nDownloading {len(doc_sets)} PDF(s)...")
        downloaded, skipped, failed = self.download_pdfs(
            doc_sets, product_url, output_dir
        )

        print(f"\n{'=' * 80}")
        print(
            f"All done! {downloaded} downloaded, {skipped} skipped "
            f"(already existed), {failed} failed."
        )
        print(f"Output is in '{output_dir}/'")

        return sorted(doc_sets)

    def discover_doc_sets(self, product_url: str) -> dict[str, str]:
        """Crawl the product's index pages and collect every doc set root.

        Returns a mapping of doc set root URL (e.g.
        https://learn.microsoft.com/en-us/entra/identity/authentication/,
        or .../powershell/scripting/?view=powershell-7.6 for versioned doc
        sets) to its toc.json URL (including any ?view= parameter).
        """
        product_path = urlparse(product_url).path
        doc_sets: dict[str, str] = {}
        to_visit = [product_url]
        visited: set[str] = set()
        # Content pages referenced with an explicit "?view=" parameter
        # (e.g. /powershell/dsc/overview?view=dsc-1.1) — fetched later for
        # their <meta> version declarations.
        meta_pages: set[str] = set()

        while to_visit:
            page_url = to_visit.pop(0)
            if page_url in visited:
                continue
            visited.add(page_url)

            print(f"  Scanning: {page_url}")
            for link in self._collect_internal_links(
                page_url, product_url, doc_sets, meta_pages
            ):
                link_path = urlparse(link).path
                # The doc set root may sit at any depth between the link's
                # parent directory and the product root, so probe each one.
                for dir_path in self._ancestor_dirs(link_path, product_path):
                    self._register_doc_set(dir_path, doc_sets)
                # Only index pages (trailing "/") act as hubs linking to
                # further areas, so only those are worth crawling.
                if link.endswith("/") and link not in visited:
                    to_visit.append(link)

        # Doc set roots found above carry no version info. Versioned doc
        # sets publish one PDF per version, declared via <meta> tags on
        # their pages, so probe one page per doc set to register every
        # version as its own doc set.
        for root_url in sorted(doc_sets):
            page = self._fetch_page_meta(root_url)
            if page is None or page[1].find("meta", attrs={"name": "toc_rel"}) is None:
                # Some hub pages (e.g. /powershell/dsc/) carry no <meta>
                # tags at all; fall back to the first content page listed
                # in the doc set's toc.json.
                content_page = self._first_content_page(root_url)
                if content_page is not None:
                    page = self._fetch_page_meta(content_page)
            if page is not None:
                self._register_doc_set_from_page(
                    page[0], page[1], product_path, doc_sets
                )

        # Version-specific links may reference versions the doc set's own
        # pages don't declare (e.g. the PowerShell hub links DSC 1.1 / 2.0
        # overviews), so harvest those pages' <meta> tags as well.
        for page_url in sorted(meta_pages):
            page = self._fetch_page_meta(page_url)
            if page is not None:
                self._register_doc_set_from_page(
                    page[0], page[1], product_path, doc_sets
                )

        # Doc sets that publish versioned PDFs have no unversioned PDF
        # (the endpoint answers 400 for the bare toc.json), so drop the
        # unversioned entry wherever versioned ones were found.
        versioned_roots = {
            root_url.split("?view=")[0]
            for root_url in doc_sets
            if "?view=" in root_url
        }
        for root_url in [
            r for r in doc_sets if "?view=" not in r and r in versioned_roots
        ]:
            del doc_sets[root_url]

        return doc_sets

    def download_pdfs(
        self, doc_sets: dict[str, str], product_url: str, output_dir: str
    ) -> tuple[int, int, int]:
        """Download the PDF for every doc set, mirroring the site's directory
        structure. Returns (downloaded, skipped, failed) counts."""
        product_path = urlparse(product_url).path
        product_slug = product_path.rstrip("/").rsplit("/", 1)[-1]

        downloaded = skipped = failed = 0
        total = len(doc_sets)
        failed_roots: list[str] = []

        for i, root_url in enumerate(sorted(doc_sets), 1):
            rel_path = urlparse(root_url).path[len(product_path):].strip("/")
            if rel_path:
                *sub_dirs, file_name = rel_path.split("/")
                dest_dir = os.path.join(output_dir, *sub_dirs)
            else:
                # The product root itself is a doc set (e.g. /en-us/entra/).
                sub_dirs, file_name = [], product_slug
                dest_dir = output_dir
            # Versioned doc sets are keyed with "?view=<moniker>"; mirror
            # the version in the file name so versions coexist, e.g.
            # "scripting (powershell-7.6).pdf".
            view = parse_qs(urlparse(root_url).query).get("view", [None])[0]
            if view:
                safe_view = re.sub(r'[<>:"/\\|?*]', "_", view)
                file_name = f"{file_name} ({safe_view})"
            dest_path = os.path.join(dest_dir, f"{file_name}.pdf")

            print(f"\n  [{i}/{total}] {root_url}")
            if os.path.exists(dest_path):
                print(f"      Already exists, skipping: {dest_path}")
                skipped += 1
                continue

            if self._download_pdf(doc_sets[root_url], dest_path):
                downloaded += 1
            else:
                failed += 1
                failed_roots.append(root_url)
            time.sleep(PDF_DOWNLOAD_DELAY)

        if failed_roots:
            print(f"\nFailed doc sets (re-run to retry these):")
            for root_url in failed_roots:
                print(f"  - {root_url}")

        return downloaded, skipped, failed

    def _download_pdf(self, toc_url: str, dest_path: str) -> bool:
        """Download the PDF generated for a toc.json, streaming to disk."""
        pdf_url = PDF_ENDPOINT_URL + quote(toc_url, safe="")
        try:
            response = self.http_client.get(pdf_url, stream=True, timeout=PDF_TIMEOUT)
        except requests.RequestException as e:
            print(f"      Error downloading PDF: {e}")
            return False

        if response.status_code != 200:
            # The endpoint reports its own errors via X-Pdf-Error-Message,
            # e.g. 404 "Invalid input url." for toc URLs it can't render.
            # These are permanent conditions, not worth retrying.
            reason = response.headers.get("X-Pdf-Error-Message", "").strip()
            detail = f" ({reason})" if reason else ""
            print(
                f"      No PDF available: HTTP {response.status_code}{detail} "
                f"for {toc_url}"
            )
            response.close()
            return False

        content_type = response.headers.get("Content-Type", "")
        if "text/html" in content_type:
            # Very large doc sets return an index page linking to one PDF
            # per top-level section instead of a single PDF.
            return self._download_split_pdfs(response, dest_path)
        return self._save_pdf_stream(response, dest_path)

    def _save_pdf_stream(self, response: requests.Response, dest_path: str) -> bool:
        """Stream a PDF response body to a file.

        Writes to a .part file first and renames on success, so an
        interrupted download never leaves a corrupt partial PDF behind
        (which would be silently skipped as 'already exists' on re-run).
        """
        part_path = dest_path + ".part"
        try:
            # Created here (not before the request) so failed doc sets
            # don't leave empty directories all over the output tree.
            os.makedirs(os.path.dirname(dest_path), exist_ok=True)
            with open(part_path, "wb") as f:
                for chunk in response.iter_content(chunk_size=DOWNLOAD_CHUNK_SIZE):
                    if chunk:
                        f.write(chunk)
        except (OSError, requests.RequestException) as e:
            print(f"      Error downloading/writing {dest_path}: {e}")
            response.close()
            try:
                os.remove(part_path)
            except OSError:
                pass
            return False
        response.close()
        os.replace(part_path, dest_path)

        size_mb = os.path.getsize(dest_path) / (1024 * 1024)
        print(f"      Saved: {dest_path} ({size_mb:.1f} MB)")
        return True

    def _download_split_pdfs(
        self, response: requests.Response, dest_path: str
    ) -> bool:
        """Download the individual PDFs linked from a split-PDF index page."""
        page_url = response.url
        soup = BeautifulSoup(response.content, "html.parser")
        response.close()

        links = sorted(
            {
                urljoin(page_url, anchor["href"])
                for anchor in soup.find_all("a", href=True)
                if "/pdf?" in anchor["href"]
            }
        )
        if not links:
            print(f"      Warning: no PDF links found at {page_url}")
            return False

        print(f"      Split into {len(links)} PDF(s)")
        base_name, _ = os.path.splitext(dest_path)
        all_ok = True
        for j, link in enumerate(links, 1):
            part_path = f"{base_name}-{j:02d}.pdf"
            if os.path.exists(part_path):
                # Allow resuming a partially-completed split download.
                print(f"      Already exists, skipping: {part_path}")
                continue
            try:
                part_response = self.http_client.get(
                    link, stream=True, timeout=PDF_TIMEOUT
                )
            except requests.RequestException as e:
                print(f"      Error downloading split PDF: {e}")
                all_ok = False
                continue
            if part_response.status_code != 200:
                reason = part_response.headers.get("X-Pdf-Error-Message", "").strip()
                status = part_response.status_code
                part_response.close()
                detail = f" ({reason})" if reason else ""
                print(
                    f"      Error downloading split PDF: HTTP {status}{detail}"
                )
                all_ok = False
                continue
            all_ok = self._save_pdf_stream(part_response, part_path) and all_ok
        return all_ok

    def _register_doc_set(self, dir_path: str, doc_sets: dict[str, str]) -> None:
        """Record a directory as a doc set if it hosts a toc.json."""
        dir_url = f"https://{LEARN_HOST}" + dir_path
        if self._probe_toc(dir_url):
            doc_sets.setdefault(dir_url, dir_url + TOC_FILENAME)

    def _probe_toc(self, dir_url: str) -> bool:
        """Check whether a directory hosts a toc.json (i.e. is a doc set)."""
        return self._probe_toc_url(dir_url + TOC_FILENAME)

    def _probe_toc_url(self, toc_url: str) -> bool:
        """Check whether a toc.json URL (possibly carrying a ?view=
        parameter) exists and returns JSON."""
        if toc_url in self._toc_cache:
            return self._toc_cache[toc_url]
        exists = False
        try:
            # stream=True: only the response headers are fetched, so probing
            # doesn't download the (potentially large) toc.json body.
            response = self.http_client.get(toc_url, stream=True)
            exists = (
                response.status_code == 200
                and response.headers.get("Content-Type", "").startswith(
                    "application/json"
                )
            )
            response.close()
        except requests.RequestException:
            exists = False
        self._toc_cache[toc_url] = exists
        return exists

    def _doc_set_of_page(
        self, page_url: str, soup: BeautifulSoup
    ) -> list[tuple[str, str]]:
        """The doc set(s) a page declares it belongs to, read from its
        <meta> tags, as (root_url, toc_url) pairs.

        Every Learn page declares its doc set's toc location (<meta
        name="toc_rel">, relative to the page) and, for versioned doc
        sets, every version it publishes (<meta name="monikers">). The
        PDF endpoint needs the version as a ?view= parameter on the
        toc.json URL, e.g. .../scripting/toc.json?view=powershell-7.6;
        each version is returned as its own pair, its root_url carrying
        the "?view=" suffix that distinguishes it.
        """
        toc_rel = soup.find("meta", attrs={"name": "toc_rel"})
        if toc_rel is None or not toc_rel.get("content"):
            return []
        toc_url = urljoin(page_url, toc_rel["content"])
        parsed = urlparse(toc_url)
        if parsed.netloc != LEARN_HOST:
            return []
        toc_dir = parsed.path.rsplit("/", 1)[0] + "/"

        monikers = [
            m["content"].strip()
            for m in soup.find_all("meta", attrs={"name": "monikers"})
            if m.get("content") and m["content"].strip()
        ]
        # Versioned doc sets have no unversioned PDF (the endpoint answers
        # 400 for the bare toc.json), so only probe the bare toc when the
        # page declares no versions.
        views: list[Optional[str]] = monikers or [None]
        pairs: list[tuple[str, str]] = []
        for view in views:
            full_toc = f"{toc_url}?view={view}" if view else toc_url
            if not self._probe_toc_url(full_toc):
                # Some versions have no toc (e.g. the "powershell-7.x"
                # alias serves HTML, not JSON) and no PDF; skip them.
                continue
            root = f"{parsed.scheme}://{parsed.netloc}{toc_dir}"
            key = f"{root}?view={view}" if view else root
            pairs.append((key, full_toc))
        return pairs

    def _register_doc_set_from_page(
        self,
        page_url: str,
        soup: BeautifulSoup,
        product_path: str,
        doc_sets: dict[str, str],
    ) -> None:
        """Register the doc set a content page belongs to, using the
        declarations in its <meta> tags — but only when the doc set is
        rooted inside the product being crawled."""
        for root_url, toc_url in self._doc_set_of_page(page_url, soup):
            if urlparse(root_url).path.startswith(product_path):
                doc_sets.setdefault(root_url, toc_url)

    def _fetch_page_meta(self, page_url: str) -> Optional[tuple[str, BeautifulSoup]]:
        """Fetch a page for <meta> harvesting, returning the final
        (post-redirect) URL and parsed markup, or None on failure."""
        try:
            response = self.http_client.get(page_url)
            response.raise_for_status()
        except requests.RequestException as e:
            print(f"  Warning: could not fetch {page_url}: {e}")
            return None
        return response.url, BeautifulSoup(response.content, "html.parser")

    def _first_content_page(self, root_url: str) -> Optional[str]:
        """Return the first content (non-index) page of a doc set, read
        from its toc.json — used when the doc set's hub page carries no
        <meta> tags to harvest."""
        try:
            response = self.http_client.get(root_url + TOC_FILENAME)
            response.raise_for_status()
            toc = response.json()
        except (requests.RequestException, ValueError):
            return None
        items = toc if isinstance(toc, list) else toc.get("items", [])
        queue = list(items)
        while queue:
            item = queue.pop(0)
            if not isinstance(item, dict):
                continue
            href = item.get("href")
            if href:
                page = urljoin(root_url, href)
                parsed = urlparse(page)
                if parsed.netloc == LEARN_HOST and not parsed.path.endswith("/"):
                    return page
            queue.extend(item.get("children", []))
        return None

    def _collect_internal_links(
        self,
        page_url: str,
        prefix: str,
        doc_sets: dict[str, str],
        meta_pages: set[str],
    ) -> list[str]:
        """Fetch a page and return all same-site links under a URL prefix.

        As a side effect, any doc set / version declarations in the page's
        <meta> tags are harvested into `doc_sets`, and links carrying a
        "?view=" parameter are collected in `meta_pages` for later
        harvesting."""
        try:
            response = self.http_client.get(page_url)
            response.raise_for_status()
        except requests.RequestException as e:
            print(f"  Warning: could not fetch {page_url}: {e}")
            return []

        soup = BeautifulSoup(response.content, "html.parser")
        # Harvest from the final (post-redirect) URL: some hub pages
        # (e.g. /powershell/scripting/) redirect to a concrete page whose
        # URL carries the doc set's default version.
        self._register_doc_set_from_page(
            response.url, soup, urlparse(prefix).path, doc_sets
        )

        links = set()
        for anchor in soup.find_all("a", href=True):
            parsed = urlparse(urljoin(page_url, anchor["href"]))
            if parsed.netloc != LEARN_HOST:
                continue
            link = f"{parsed.scheme}://{parsed.netloc}{parsed.path}"
            if not link.startswith(prefix):
                continue
            links.add(link)
            view = parse_qs(parsed.query).get("view", [None])[0]
            if view:
                meta_pages.add(f"{link}?view={view}")
        return sorted(links)

    @staticmethod
    def _normalize_index_url(url: str) -> str:
        """Ensure an index URL has a trailing slash so prefix matching works."""
        return url if url.endswith("/") else url + "/"

    @staticmethod
    def _product_root_url(url: str) -> str:
        """The top-level hub URL of a product, i.e. the locale and product
        segments of any URL beneath it:
        https://learn.microsoft.com/en-us/windows/resources/ ->
        https://learn.microsoft.com/en-us/windows/."""
        parsed = urlparse(url)
        segments = [s for s in parsed.path.split("/") if s][:2]
        return f"{parsed.scheme}://{parsed.netloc}/{'/'.join(segments)}/"

    @staticmethod
    def _ancestor_dirs(link_path: str, product_path: str) -> list[str]:
        """All directories from a link's parent up to (and including) the
        product root. For index links (trailing '/'), the link's own
        directory is included."""
        dirs = []
        path = link_path if link_path.endswith("/") else link_path.rsplit("/", 1)[0] + "/"
        product_depth = len(product_path.rstrip("/"))
        while len(path.rstrip("/")) > product_depth:
            dirs.append(path)
            path = path.rsplit("/", 2)[0] + "/"
        dirs.append(product_path)
        return dirs

    def _fetch_page_title(self, url: str) -> str:
        """Fetch a page and extract its h1 title (used for the output folder)."""
        try:
            response = self.http_client.get(url)
            response.raise_for_status()
            soup = BeautifulSoup(response.content, "html.parser")
            h1 = soup.find("h1")
            if h1 and h1.get_text(strip=True):
                return h1.get_text(strip=True)
        except requests.RequestException as e:
            print(f"  Warning: could not fetch page title: {e}")
        return urlparse(url).path.rstrip("/").rsplit("/", 1)[-1]


# =============================================================================
# Course Processor
# =============================================================================


class CourseProcessor:
    """Main processor for extracting and generating course content."""

    def __init__(
        self,
        catalog_service: Optional[CatalogService] = None,
        content_service: Optional[ContentService] = None,
        html_generator: Optional[HtmlGenerator] = None,
        pdf_generator: Optional[PdfGenerator] = None,
    ):
        self.catalog_service = catalog_service or CatalogService()
        self.content_service = content_service or ContentService()
        self.html_generator = html_generator or HtmlGenerator(self.content_service)
        self.pdf_generator = pdf_generator or PdfGenerator()
        self._pending_html_files: list[str] = []

    def process_course(
        self, course_url: str, output_base: str = OUTPUT_BASE_DIR
    ) -> list[str]:
        """Process a course and generate all output files."""
        print(f"\nFetching learning paths from: {course_url}")
        print("=" * 80)

        catalog = self.catalog_service.fetch()
        if not catalog:
            print("Failed to fetch catalog.")
            return []

        # The course catalog entry always has a title, even when the course's
        # own landing page 404s (this happens for some courses on Learn), so
        # prefer it over scraping the page and falling back to the URL slug.
        course = self.catalog_service.get_course(course_url)
        if not course:
            return []

        course_title = course.get("title") or self._fetch_course_title(course_url)
        course_dir_name = self._sanitize_dir_name(course_title)
        course_output_dir = os.path.join(output_base, course_dir_name)

        paths = self.catalog_service.learning_paths_for_course(course)

        if not paths:
            print("\nNo learning paths found.")
            return []

        self._display_learning_paths(paths)

        os.makedirs(course_output_dir, exist_ok=True)
        print(f"\n  Course: {course_title}")
        print(f"  Output directory: {course_output_dir}/")

        self._pending_html_files = []
        for i, path in enumerate(paths, 1):
            self._process_learning_path(path, i, course_output_dir)

        self._generate_pending_pdfs()

        print(f"\n{'=' * 80}")
        print(f"All done! Output is in '{course_output_dir}/'")

        return paths

    def process_learning_path(
        self, path_url: str, output_base: str = OUTPUT_BASE_DIR
    ) -> list[str]:
        """Process a learning path directly (without a course wrapper)."""
        print(f"\nFetching learning path: {path_url}")
        print("=" * 80)

        path_data = self.content_service.fetch_page(path_url)
        path_dir_name = self._sanitize_dir_name(path_data.title)
        path_output_dir = os.path.join(output_base, path_dir_name)

        catalog = self.catalog_service.fetch()
        if not catalog:
            print("Failed to fetch catalog.")
            return []

        os.makedirs(path_output_dir, exist_ok=True)
        print(f"\n  Learning Path: {path_data.title}")
        print(f"  Output directory: {path_output_dir}/")

        modules = self.catalog_service.get_learning_path_modules(path_url)

        if not modules:
            print(f"  No modules found for this learning path.")
            return []

        self._pending_html_files = []
        for j, module_url in enumerate(modules, 1):
            self._process_module(module_url, j, path_output_dir)

        self._generate_pending_pdfs()

        print(f"\n{'=' * 80}")
        print(f"All done! Output is in '{path_output_dir}/'")

        return modules

    def process_module(
        self, module_url: str, output_base: str = OUTPUT_BASE_DIR
    ) -> None:
        """Process a module URL directly (without a course or learning path)."""
        print(f"\nFetching module: {module_url}")
        print("=" * 80)

        module_data = self.content_service.fetch_page(module_url)
        module_dir_name = self._sanitize_dir_name(module_data.title)
        module_output_dir = os.path.join(output_base, module_dir_name)

        os.makedirs(module_output_dir, exist_ok=True)
        print(f"\n  Module: {module_data.title}")
        print(f"  Output directory: {module_output_dir}/")

        self._pending_html_files = []
        self._process_module(module_url, 1, module_output_dir, module_data=module_data)
        self._generate_pending_pdfs()

        print(f"\n{'=' * 80}")
        print(f"All done! Output is in '{module_output_dir}/'")

    def _fetch_course_title(self, course_url: str) -> str:
        """Fetch the course page and extract the h1 title."""
        try:
            page_content = self.content_service.fetch_page(course_url)
            return page_content.title
        except Exception as e:
            print(f"Warning: Could not fetch course title: {e}")
            # Fallback to extracting from URL
            return course_url.rstrip("/").split("/")[-1]

    def _display_learning_paths(self, paths: list[str]) -> None:
        """Display the found learning paths."""
        print(f"\nFound {len(paths)} learning path(s):\n")
        for i, path in enumerate(paths, 1):
            print(f"{i}. {path}")
        print("\n" + "=" * 80)
        print("Creating directories and generating content...")

    def _process_learning_path(
        self, path_url: str, index: int, output_base: str
    ) -> None:
        """Process a single learning path."""
        print(f"\nFetching learning path page: {path_url}")

        path_data = self.content_service.fetch_page(path_url)
        path_name = self._sanitize_dir_name(path_data.title)
        numbered_name = f"{index:02d}-{path_name}"
        path_dir = os.path.join(output_base, numbered_name)

        os.makedirs(path_dir, exist_ok=True)
        print(f"\nLearning Path: {path_data.title}")
        print(f"  Created: {path_dir}/")

        modules = self.catalog_service.get_learning_path_modules(path_url)

        if modules:
            for j, module_url in enumerate(modules, 1):
                self._process_module(module_url, j, path_dir)
        else:
            print(f"    (No modules found for this learning path)")

    def _process_module(
        self,
        module_url: str,
        index: int,
        path_dir: str,
        module_data: Optional[PageContent] = None,
    ) -> None:
        """Process a single module. `module_data` can be passed in when the
        caller already fetched the module page, to avoid fetching it twice."""
        if module_data is None:
            module_data = self.content_service.fetch_page(module_url)
        print(f"\n    Module: {module_data.title}")

        print(f"      Fetching units...")
        unit_links = self.content_service.fetch_unit_links(module_url)

        if not unit_links:
            print(f"      No units found for this module")
            return

        print(f"      Found {len(unit_links)} unit(s)")

        numbered_prefix = f"{index:02d}"
        html_file = self.html_generator.generate_module_html(
            module_data, unit_links, path_dir, numbered_prefix
        )
        if not html_file:
            return
        print(f"      Generated: {html_file}")
        self._pending_html_files.append(html_file)

    def _generate_pending_pdfs(self) -> None:
        """Convert all HTML files generated so far to PDF in one batch,
        reusing a single browser instance instead of relaunching Chromium
        for every module."""
        if not self._pending_html_files:
            return

        print(f"\nGenerating {len(self._pending_html_files)} PDF(s)...")
        results = self.pdf_generator.generate_batch(self._pending_html_files)
        for html_file, pdf_file in results.items():
            if pdf_file:
                print(f"  Generated: {pdf_file}")

        self._pending_html_files = []

    @staticmethod
    def _sanitize_dir_name(name: str) -> str:
        """Sanitize a string to be a valid directory name."""
        # (kept short since course/path directories nest, and Windows caps a
        # full path at 260 characters by default)
        return sanitize_name(name)


# =============================================================================
# User Input
# =============================================================================


def get_url_from_user(
    default_course_url: str = DEFAULT_COURSE_URL,
    default_learning_path_url: str = DEFAULT_LEARNING_PATH_URL,
    default_module_url: str = DEFAULT_MODULE_URL,
) -> str:
    """Prompt user for a Microsoft Learn URL (course, learning path, module,
    or documentation product)."""
    print(
        f"Enter a Microsoft Learn course, learning path, module, or docs product URL"
        f"\n Course URL example: {default_course_url}"
        f"\n Learning path URL example: {default_learning_path_url}"
        f"\n Module URL example: {default_module_url}"
        f"\n Docs product URL example: {DEFAULT_DOCS_PRODUCT_URL} (downloads all PDFs)"
        f"\n Or enter {DOCS_DIRECTORY_URL} to browse and pick a product"
        f"\n  (press Enter to use default course URL: {default_course_url}):"
    )
    url = input("> ").strip()
    url = clean_url(url) if url else default_course_url
    return url if url else default_course_url


def choose_docs_product() -> Optional[str]:
    """Fetch the Learn docs directory and let the user pick a product.

    Returns the chosen product URL (e.g. https://learn.microsoft.com/en-us/entra/)
    or None if the user cancels or the directory can't be fetched."""
    print(f"\nFetching product directory: {DOCS_DIRECTORY_URL}")
    try:
        http_client = HttpClient()
        response = http_client.get(DOCS_DIRECTORY_URL)
        response.raise_for_status()
    except requests.RequestException as e:
        print(f"Error fetching docs directory: {e}")
        return None

    soup = BeautifulSoup(response.content, "html.parser")
    products: list[tuple[str, str]] = []
    seen: set[str] = set()
    for anchor in soup.find_all("a", href=True):
        href = anchor["href"]
        if not re.fullmatch(r"/[a-z]{2}-[a-z]{2}/[a-z0-9-]+/?", href):
            continue
        product_url = f"https://{LEARN_HOST}{href.rstrip('/')}/"
        slug = product_url.rstrip("/").rsplit("/", 1)[-1]
        if slug in ("docs", "training") or product_url in seen:
            continue
        seen.add(product_url)
        name = anchor.get_text(strip=True)
        products.append((name or slug, product_url))

    if not products:
        print("No products found in the docs directory.")
        return None

    print(f"\nFound {len(products)} products:\n")
    for i, (name, url) in enumerate(products, 1):
        print(f"{i}. {name} ({url})")

    choice = input(
        f"\nEnter a number (1-{len(products)}) to pick a product"
        f"\n (press Enter to cancel): "
    ).strip()
    if not choice.isdigit() or not 1 <= int(choice) <= len(products):
        print("No product selected.")
        return None

    return products[int(choice) - 1][1]


# =============================================================================
# Main Entry Point
# =============================================================================


def process_url(url: str) -> list[str]:
    """Process a single Microsoft Learn URL (course, path, module, or product)."""
    if is_docs_directory_url(url):
        product_url = choose_docs_product()
        return DocsDownloader().process_product(product_url) if product_url else []

    processor = CourseProcessor()

    if is_course_url(url):
        return processor.process_course(url)
    elif is_learning_path_url(url):
        return processor.process_learning_path(url)
    elif is_module_url(url):
        processor.process_module(url)
        return []
    elif is_docs_product_url(url):
        return DocsDownloader().process_product(url)
    else:
        print(
            "Unrecognized URL type. Please provide a Microsoft Learn URL:\n"
            "  - course URL (containing '/courses/')\n"
            "  - learning path URL (containing '/paths/')\n"
            "  - module URL (containing '/modules/')\n"
            "  - docs product URL (e.g. https://learn.microsoft.com/en-us/entra/)"
        )
        return []


def main(argv: Optional[list[str]] = None) -> list[str]:
    """Main entry point. Accepts URLs as command-line arguments; with no
    arguments, prompts interactively for a single URL."""
    parser = argparse.ArgumentParser(
        description="Download Microsoft Learn courses and documentation."
    )
    parser.add_argument(
        "urls",
        nargs="*",
        help="One or more Microsoft Learn URLs to process "
        "(course, learning path, module, or docs product)",
    )
    args = parser.parse_args(argv)

    if not args.urls:
        url = get_url_from_user()
        return process_url(url)

    results: list[str] = []
    for url in args.urls:
        results.extend(process_url(clean_url(url)))
    return results


if __name__ == "__main__":
    main()
