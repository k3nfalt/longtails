import http.client
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import PurePosixPath
from urllib.parse import quote

REPOSITORY = "k3nfalt/longtails"
CONFIG = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")


def retry_delay(error, attempt):
    delay = 2 ** (attempt + 1)
    if not isinstance(error, urllib.error.HTTPError):
        return delay
    headers = error.headers or {}
    if error.code == 403 and not (
        "Retry-After" in headers
        or headers.get("X-RateLimit-Remaining") == "0"
        or "rate limit" in str(error.reason).lower()
    ):
        return None
    if error.code not in (403, 408, 429, 500, 502, 503, 504):
        return None
    retry_after = headers.get("Retry-After", "")
    reset = headers.get("X-RateLimit-Reset", "")
    if retry_after.isdigit():
        delay = max(delay, int(retry_after))
    elif headers.get("X-RateLimit-Remaining") == "0" and reset.isdigit():
        delay = max(delay, int(reset) - int(time.time()) + 1)
    elif error.code in (403, 429):
        delay = 60
    return delay if delay <= 120 else None


def read_url(url, read, token=None):
    request = urllib.request.Request(url, headers={"User-Agent": "longtails-build"})
    if token and request.host == "api.github.com" and request.type == "https":
        request.add_unredirected_header("Authorization", f"Bearer {token}")
    for attempt in range(3):
        try:
            with urllib.request.urlopen(request, timeout=300) as response:
                return read(response)
        except (OSError, http.client.HTTPException, json.JSONDecodeError) as error:
            if isinstance(error, urllib.error.HTTPError):
                error.close()
            delay = retry_delay(error, attempt)
            if attempt == 2 or delay is None:
                raise
            print(f"Cache request failed ({error}); retrying in {delay}s.", flush=True)
            time.sleep(delay)


def download_part(url, archive):
    start = archive.tell()

    def write_part(response):
        archive.seek(start)
        archive.truncate()
        download_cache(response, archive)

    read_url(url, write_part)


def download_cache(response, archive):
    total = int(response.headers.get("Content-Length", 0))
    downloaded = 0
    last_update = 0
    terminal = sys.stdout.isatty()
    try:
        while chunk := response.read(1024 * 1024):
            archive.write(chunk)
            downloaded += len(chunk)
            now = time.monotonic()
            if now - last_update >= 1 or downloaded == total:
                progress = f"{downloaded / 1024**2:.1f} MiB"
                if total:
                    progress += (
                        f" / {total / 1024**2:.1f} MiB ({downloaded / total:.0%})"
                    )
                print(
                    f"↓ Downloading cache: {progress}",
                    end="\r" if terminal else "\n",
                    flush=True,
                )
                last_update = now
        if total and downloaded != total:
            raise OSError(f"Incomplete cache download: {downloaded} of {total} bytes")
    finally:
        if terminal:
            print(flush=True)


def compatible(root, commit):
    if subprocess.run(
        ["git", "merge-base", "--is-ancestor", commit, "HEAD"],
        cwd=root,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    ).returncode:
        return False
    return all(
        subprocess.check_output(["git", "show", f"{commit}:{name}"], cwd=root)
        == (root / name).read_bytes()
        for name in CONFIG
    )


def unpack_cache(archive, root):
    build = root / ".lake/build"
    if (
        (root / ".lake").is_symlink()
        or build.is_symlink()
        or any(path.is_symlink() for path in build.rglob("*"))
    ):
        raise ValueError("Build directory contains symlinks")

    with tarfile.open(archive, "r:gz") as tar:
        members = tar.getmembers()
        for member in members:
            path = PurePosixPath(member.name)
            if (
                path.is_absolute()
                or ".." in path.parts
                or not (member.isfile() or member.isdir())
                or not (
                    member.name in CONFIG
                    or path.is_relative_to(PurePosixPath(".lake/build"))
                )
            ):
                raise ValueError(f"Unsafe cache entry: {member.name}")
        for name in CONFIG:
            if not tar.getmember(name).isfile():
                raise ValueError(f"Invalid cache configuration: {name}")
            with tar.extractfile(name) as source:
                if source.read() != (root / name).read_bytes():
                    raise ValueError(f"Cache configuration differs: {name}")
        for member in members:
            if member.name in CONFIG or member.isdir():
                continue
            target = root / member.name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.unlink(missing_ok=True)
            with tar.extractfile(member) as source, target.open("wb") as dest:
                shutil.copyfileobj(source, dest)
            target.chmod(member.mode & 0o777)
            os.utime(target, (member.mtime, member.mtime))


def find_cache(root, token=None):
    page = 1
    while True:
        releases = read_url(
            f"https://api.github.com/repos/{REPOSITORY}/releases?per_page=100&page={page}",
            json.load,
            token,
        )
        if not releases:
            return None
        for release in releases:
            if release["draft"] or not release["tag_name"].startswith("nightly-"):
                continue
            names = {a["name"] for a in release["assets"] if a["state"] == "uploaded"}
            for name in sorted(names):
                match = re.fullmatch(
                    r"(lean-build-Linux-X64-([0-9a-f]{40})\.tar\.gz)"
                    r"(?:\.part001-of-([0-9]{3}))?",
                    name,
                )
                if not match:
                    continue
                parts = [name]
                if match[3]:
                    parts = [
                        f"{match[1]}.part{i:03d}-of-{match[3]}"
                        for i in range(1, int(match[3]) + 1)
                    ]
                if parts and names.issuperset(parts) and compatible(root, match[2]):
                    return release["tag_name"], parts
        page += 1


def restore_cache(root, token=None):
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        print("Nightly cache supports Linux x64 only; building normally.", flush=True)
        return
    try:
        cache = find_cache(root, token)
        if cache is None:
            print("No compatible nightly cache found; building normally.", flush=True)
            return
        tag, names = cache
        print(f"Restoring nightly cache from {tag}...", flush=True)
        url = f"https://github.com/{REPOSITORY}/releases/download/{quote(tag, safe='')}"
        (root / ".lake").mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile(
            prefix="cache-", suffix=".tar.gz", dir=root / ".lake"
        ) as archive:
            for name in names:
                download_part(f"{url}/{name}", archive)
            archive.flush()
            print("Extracting cache...", flush=True)
            unpack_cache(archive.name, root)
        print(f"Restored nightly cache from {tag}.", flush=True)
    except (
        OSError,
        EOFError,
        ValueError,
        KeyError,
        http.client.HTTPException,
        tarfile.TarError,
        subprocess.CalledProcessError,
    ) as error:
        print(f"Nightly cache unavailable ({error}); building normally.", flush=True)
