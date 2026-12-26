"""Stage this push's Lake modules only, after all quick checks pass."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def require_modules(source, cache):
    # Missing artifacts must fail this optional step, never trigger a rebuild.
    subprocess.run(
        ["lake", "--no-build", "--wfail", "build", "No"],
        cwd=source, check=True, stdout=subprocess.DEVNULL,
        env=dict(os.environ, LAKE_ARTIFACT_CACHE="true", LAKE_CACHE_DIR=str(cache)),
    )


def stage(source, cache):
    with tempfile.TemporaryDirectory(dir=cache.parent) as work:
        fresh = Path(work) / "modules"
        fresh.mkdir()
        # Lake accumulates old input mappings. Let Lake recreate a library-only
        # index from this build's traces, against the existing artifact files.
        artifacts = fresh / "artifacts"
        artifacts.symlink_to(cache / "artifacts")
        require_modules(source, fresh)
        artifacts.unlink()
        artifacts.mkdir()

        # This is the pinned Lake format. Skip publication if the format
        # changes. Never include native objects, executables or stale modules.
        files = set()
        entries = (fresh / "inputs/no.jsonl").read_text().splitlines()
        for entry in entries:
            _, outputs = json.loads(entry)
            if set(outputs) != {"o", "i", "c"} or len(outputs["o"]) != 1:
                raise ValueError("unexpected Lake module outputs")
            for ext, key in [("olean", outputs["o"][0]), ("ilean", outputs["i"]), ("c", outputs["c"])]:
                if not key.isdecimal():
                    raise ValueError("invalid Lake artifact key")
                files.add(f"{key}.{ext}")
        for name in files:
            os.link(cache / "artifacts" / name, artifacts / name)

        # Check a clean restore before making the snapshot available to save.
        clean = shutil.copytree(source, Path(work) / "formal", ignore=shutil.ignore_patterns(".lake"))
        require_modules(clean, fresh)
        cache.rename(Path(work) / "old")
        fresh.rename(cache)
        print(f"Staged {len(entries)} modules in {len(files)} files")


if __name__ == "__main__":
    stage(Path("formal"), Path(os.environ["RUNNER_TEMP"]) / "lean-modules")
