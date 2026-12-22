#!/usr/bin/env python3
"""Kernel replay of every PROJECT module in the import closure of the given modules (default: the
whole library root `LISPowerLaw` plus every frozen T file). Each module's own declarations are
replayed by the kernel against the environment of its imports; Mathlib is trusted at its pinned
revision (not replayed). Two checks per module:
* ReplayOne.lean (every module): the replay code of the toolchain's leanchecker for exactly that
  module, plus a count check: constants replayed + skipped unsafe = constants the environment
  attributes to the module, and no skipped `partial` constant.
* leanchecker (the toolchain's lean4checker), for every module whose name does not prefix another
  module of the tree: `leanchecker M` replays every module M prefixes (LeanChecker.lean:110), so on
  the root `LISPowerLaw` it replays the whole library in one process (60 GB, OOM, 2026-12-20).

usage: replay.py [--root DIR] [--jobs N] [MODULE ...]
Prints one line per module (`OK M replayed=r declared=d unsafe=u leanchecker=OK|prefix`), the
totals, and `REPLAY: PASS (n modules)` or `REPLAY: FAIL`. Exit 1 on failure.
Run on a built, quiescent tree with resource limits. See axiom_check.py for the trust assumptions."""
import argparse, concurrent.futures as cf, os, re, subprocess, sys

ap = argparse.ArgumentParser()
ap.add_argument("--root", default=".")
ap.add_argument("--jobs", type=int, default=4)
ap.add_argument("--toolchain")
ap.add_argument("modules", nargs="*")
a = ap.parse_args()
if a.toolchain is None:
    r = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=a.root, capture_output=True, text=True)
    if r.returncode:
        ap.error("could not locate the active Lean toolchain: " + r.stderr.strip())
    a.toolchain = r.stdout.strip()

LIB = "LISPowerLaw"


def path_of(mod):
    return os.path.join(a.root, *mod.split(".")) + ".lean"


def mask_comments(src):
    """Blank out nested `/- -/` block comments and `--` line comments, keeping newlines."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; out.append("  "); i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1; out.append("  "); i += 2
        elif depth:
            out.append("\n" if src[i] == "\n" else " "); i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i); j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def imports(mod):
    """Imports of the module header only (Lean allows imports only there): comments are masked, and
    reading stops at the first line that is not blank, `module`, `prelude` or an import, so string
    literals and later text can never be read as imports."""
    out = []
    for line in mask_comments(open(path_of(mod)).read()).splitlines():
        if not line.strip() or re.match(r"^\s*(?:module|prelude)\s*$", line):
            continue
        m = re.match(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)\s*$", line)
        if not m:
            break
        if m.group(1) == LIB or m.group(1).startswith(LIB + "."):
            out.append(m.group(1))
    return out


mods = a.modules or [LIB] + sorted(
    f"{LIB}.Frozen.{f[:-5]}" for f in os.listdir(os.path.join(a.root, LIB, "Frozen")) if f.startswith("T"))
seen, todo = set(), list(mods)
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    todo += imports(m)
checker = os.path.join(a.toolchain, "bin", "leanchecker")
lean = os.path.join(a.toolchain, "bin", "lean")
lib_mods = {os.path.relpath(os.path.join(d, f), a.root)[:-5].replace(os.sep, ".")
            for d, _, fs in os.walk(os.path.join(a.root, LIB)) for f in fs if f.endswith(".lean")} | {LIB}
one = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ReplayOne.lean")
COUNT = re.compile(r"^REPLAYED (\d+) DECLARED (\d+) SKIPPED_UNSAFE (\d+) SKIPPED_PARTIAL (\d+)$", re.M)


def run(m):
    r1 = subprocess.run(["nice", "lake", "env", lean, "--run", one, m], cwd=a.root, capture_output=True, text=True)
    out1 = r1.stdout + r1.stderr
    c = COUNT.search(out1)
    cnt = tuple(map(int, c.groups())) if c else None
    ok = r1.returncode == 0 and cnt is not None and cnt[0] + cnt[2] == cnt[1] and cnt[3] == 0
    if any(x.startswith(m + ".") for x in lib_mods):
        lc = "prefix"
    else:
        r2 = subprocess.run(["nice", "lake", "env", checker, m], cwd=a.root, capture_output=True, text=True)
        lc = "OK" if r2.returncode == 0 else "FAIL"
        ok = ok and r2.returncode == 0
        if r2.returncode:
            out1 += "\nleanchecker: " + (r2.stdout + r2.stderr).strip()[-400:]
    return m, ok, cnt, lc, out1.strip()[-800:]


bad, tot = 0, [0, 0, 0, 0]
with cf.ThreadPoolExecutor(a.jobs) as ex:
    for m, ok, cnt, lc, out in ex.map(run, sorted(seen)):
        bad += not ok
        if cnt:
            tot = [x + y for x, y in zip(tot, cnt)]
        info = (f" replayed={cnt[0]} declared={cnt[1]} unsafe={cnt[2]} partial={cnt[3]}" if cnt else "") + f" leanchecker={lc}"
        print(("OK   " if ok else "FAIL ") + m + info + ("" if ok else "\n    " + out.replace("\n", "\n    ")))
print(f"TOTALS: replayed={tot[0]} declared={tot[1]} skipped_unsafe={tot[2]} skipped_partial={tot[3]}")
print(f"REPLAY: {'PASS' if not bad else 'FAIL'} ({len(seen)} modules, {bad} failed)")
sys.exit(1 if bad else 0)
