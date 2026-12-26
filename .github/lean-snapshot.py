"""Stage Lake modules and quick-build objects after all checks pass."""
import json
import os
from pathlib import Path
import subprocess
import tempfile


def require_modules(source, cache, config, targets):
    # Missing artifacts must fail this optional step, never trigger a rebuild.
    subprocess.run(
        ["lake", "-f", str(config), "--no-build", "--wfail", "build", "No", *targets],
        cwd=source, check=True, stdout=subprocess.DEVNULL,
        env=dict(os.environ, LAKE_ARTIFACT_CACHE="true", LAKE_CACHE_DIR=str(cache)),
    )


def stage(source, cache):
    # This job starts with an empty build directory. Ask Lake for the
    # object facets used here, including those of executable roots. Lake
    # keys them by generated C, compiler, platform and quick-build flags.
    config = cache.parent / "no-check.toml"
    suffix = ".c.o.export.trace"
    targets = [f"+{p.name.removesuffix(suffix)}:o"
               for p in (source / ".lake/build/ir").glob(f"*{suffix}")]
    if not targets:
        raise ValueError("missing Lake object traces")
    with tempfile.TemporaryDirectory(dir=cache.parent) as work:
        fresh = Path(work) / "modules"
        fresh.mkdir()
        # Recreate just this build's mappings. Never request executable
        # targets here. Each new workspace links both drivers afresh.
        artifacts = fresh / "artifacts"
        artifacts.symlink_to(cache / "artifacts")
        require_modules(source, fresh, config, targets)
        artifacts.unlink()
        artifacts.mkdir()

        # This is the pinned Lake format. Skip publication if it changes.
        files = set()
        entries = (fresh / "inputs/no.jsonl").read_text().splitlines()
        for entry in entries:
            _, outputs = json.loads(entry)
            if isinstance(outputs, str):
                parts = [("o", outputs)]
            elif set(outputs) == {"o", "i", "c"} and len(outputs["o"]) == 1:
                parts = [("olean", outputs["o"][0]), ("ilean", outputs["i"]), ("c", outputs["c"])]
            else:
                raise ValueError("unexpected Lake outputs")
            for ext, key in parts:
                if not key.isdecimal():
                    raise ValueError("invalid Lake artifact key")
                files.add(f"{key}.{ext}")
        for name in files:
            os.link(cache / "artifacts" / name, artifacts / name)

        # Check the same inputs with no local build traces.
        clean = Path(work) / "clean.toml"
        clean.write_text(f'buildDir = {json.dumps(str(Path(work) / "build"))}\n' + config.read_text())
        require_modules(source, fresh, clean, targets)
        cache.rename(Path(work) / "old")
        fresh.rename(cache)
        print(f"Staged {len(entries)} mappings in {len(files)} files")


if __name__ == "__main__":
    stage(Path("formal"), Path(os.environ["RUNNER_TEMP"]) / "lean-modules")
