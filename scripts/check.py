#!/usr/bin/env python3
"""Build the H2 reuse bundle inside the pinned formal-conjectures Lake environment."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ROGERS_URL = "https://github.com/AxiomMath/RogersRamanujan.git"
ROGERS_REV = "f391e2763f47243d4c252604aad65bbb2a22751a"
FORMAL_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+([\w.]+)")
AXIOM_REPORT = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def git(cwd, *args):
    return subprocess.check_output(["git", "-C", str(cwd), *args], text=True).strip()


def require_revision(path, expected):
    actual = git(path, "rev-parse", "HEAD")
    if actual != expected:
        raise SystemExit(f"{path}: expected commit {expected}, found {actual}")


def prepare_rogers(build, source):
    checkout = build / "rogers"
    if not checkout.exists():
        subprocess.run(["git", "-c", "core.autocrlf=false", "clone", "--no-checkout",
                        source, str(checkout)], check=True)
    subprocess.run(["git", "-C", str(checkout), "checkout", "--detach", ROGERS_REV],
                   check=True)
    patch = ROOT / "patches" / "rogers-lean-4.33.1.patch"
    applied = subprocess.run(["git", "-C", str(checkout), "apply", "--reverse", "--check",
                              str(patch)], capture_output=True)
    if applied.returncode != 0:
        subprocess.run(["git", "-C", str(checkout), "apply", str(patch)], check=True)
    return checkout


def collect(roots):
    modules = {}

    def add(module):
        if module in modules:
            return
        base = roots[module.split(".")[0]] if "." in module else roots["H2"]
        file = base.joinpath(*module.split(".")).with_suffix(".lean")
        imports = IMPORT.findall(file.read_text(encoding="utf-8-sig"))
        dependencies = {name for name in imports if name.split(".")[0] in roots
                        or name.startswith("H2")}
        modules[module] = base, file, dependencies
        for dependency in dependencies:
            add(dependency)

    add("H2Bundle")
    return modules


def compile_module(module, modules, build, env):
    base, file, _ = modules[module]
    path = Path(*module.split("."))
    output = (build / "olean" / path).with_suffix(".olean")
    log = (build / "logs" / path).with_suffix(".log")
    output.parent.mkdir(parents=True, exist_ok=True)
    log.parent.mkdir(parents=True, exist_ok=True)
    print(f"Building {module}", flush=True)
    result = subprocess.run(["lean", "-j", "2", f"--root={base}",
                             "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                             "-o", str(output), str(file)], env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    log.write_text(result.stdout, encoding="utf-8")
    unexpected = {a.strip() for group in AXIOM_REPORT.findall(result.stdout)
                  for a in group.split(",")} - ALLOWED
    if result.returncode or unexpected or "declaration uses 'sorry'" in result.stdout:
        print(result.stdout, flush=True)
        raise RuntimeError(f"{module}: Lean exit {result.returncode}, unexpected axioms "
                           f"{unexpected}; see {log}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", required=True, type=Path,
                        help="A fresh directory for this check.")
    parser.add_argument("--rogers-source", default=ROGERS_URL,
                        help="Optional local mirror of the pinned RogersRamanujan repository.")
    parser.add_argument("--jobs", default=2, type=int)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    formal = Path.cwd()
    require_revision(formal, FORMAL_REV)
    require_revision(formal / ".lake/packages/mathlib", MATHLIB_REV)
    env = dict(os.environ)
    lake_path = env.get("LEAN_PATH")
    if not lake_path:
        raise SystemExit("Run this script under lake env from the formal-conjectures checkout.")
    version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    if not re.search(r"\bversion 4\.33\.1(?:,|\s)", version):
        raise SystemExit(f"Expected Lean 4.33.1, found {version}")
    build = args.build_dir.resolve()
    build.mkdir(parents=True, exist_ok=False)
    env["LEAN_PATH"] = str(build / "olean") + os.pathsep + lake_path
    roots = {"H2": ROOT / "lean", "RogersRamanujan": prepare_rogers(build, args.rogers_source),
             "LeanPlayground": ROOT / "vendor/lean-playground", "TauCeti": ROOT / "vendor/tauceti"}
    modules = collect(roots)
    pending = set(modules)
    done = set()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        while pending or running:
            ready = sorted(module for module in pending if modules[module][2] <= done)
            for module in ready[:args.jobs - len(running)]:
                running[pool.submit(compile_module, module, modules, build, env)] = module
                pending.remove(module)
            if not running:
                raise RuntimeError(f"Unresolved imports: {sorted(pending)}")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in finished:
                task.result()
                done.add(running.pop(task))
    audit = build / "logs/H2Bundle.log"
    print(audit.read_text(encoding="utf-8"), end="")
    print(f"Checked {len(done)} source modules with {version}.")


if __name__ == "__main__":
    main()

