"""Replay the Lean source in an empty temporary directory. Python 3.8+."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
MODULES = [("A383592", "Lean", 13), ("AllBases", "A383592", 28),
           ("Arithmetic", "AllBases", 8), ("SmallBases", "Arithmetic", 17)]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
BLOCKED = r"\b(?:axiom|axioms_decl|sorry|sorryAx|admit|native_decide|ofReduceBool|unsafe|extern)\b"


def require(test, error):
    if not test:
        raise RuntimeError(error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.8.0 executable")
    args = parser.parse_args()
    executable = shutil.which(args.lean)
    require(executable, "Lean not found. Supply --lean followed by the executable path.")
    lean = str(Path(executable).absolute())
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    def run(cwd, *args):
        result = subprocess.run([lean, *args], cwd=cwd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        print(result.stdout.strip(), flush=True)
        require(result.returncode == 0, "Lean exited with code " + str(result.returncode))
        return result.stdout
    with tempfile.TemporaryDirectory(prefix="replay-383592-") as temp:
        work = Path(temp)
        env["LEAN_PATH"] = str(work)
        shutil.copyfile(ROOT/"lean-toolchain", work/"lean-toolchain")
        version = run(work, "--version")
        require(re.search(r"version 4\.8\.0\b", version), "Please use Lean 4.8.0.")
        total = 0
        print("Fresh build. Only source files and toolchain pin copied. Trust level 0.")
        for module, dependency, expected in MODULES:
            filename = module + ".lean"
            data = (ROOT/filename).read_bytes()
            code = data.decode("utf-8-sig")
            print(filename, "SHA256", hashlib.sha256(data).hexdigest(), flush=True)
            require(re.findall(r"(?m)^import\s+([^\n\r]+)", code)==[dependency],
                    "Unexpected import in " + filename)
            require(not re.search(BLOCKED, code), "Unexpected proof shortcut in " + filename)
            signatures = re.findall(r"(?m)^#print axioms (\S+)", code)
            require(len(set(signatures)) == len(signatures) == expected, "Missing audit target")
            (work/filename).write_bytes(data)
            out = run(work, "--trust=0", "-o", module+".olean", filename)
            require(not re.search(r"(?i)warning:|error:|\bsorryAx\b", out), "Lean diagnostic")
            reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", out)
            clean = re.findall(r"'([^']+)' does not depend on any axioms", out)
            require(sorted([name for name,_ in reports]+clean) == sorted(signatures),
                    "Unexpected or missing #print axioms output")
            for name, declarations in reports:
                used = set(a.strip() for a in declarations.split(",") if a.strip())
                require(used <= PERMITTED, name + " unexpected assumptions: " + repr(used-PERMITTED))
            total += len(signatures)
            print(filename, "OK;", expected, "audited declarations.", flush=True)
        print("PASS.", total, "audits. No unapproved axiom dependencies.")


if __name__ == "__main__":
    main()

