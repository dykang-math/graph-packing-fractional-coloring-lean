"""Export the checked Paper02 proof closure locally and replay it.

No project file is modified. Only the size, digest and checker responses are
logged. The export and temporary checker configuration are discarded.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import audit


def run(args, **options):
    return subprocess.run(args, cwd=audit.ROOT, text=True, check=True, **options)


def inspect(file, roots):
    names = {0: ""}
    axioms = set()
    theorems = set()
    digest = sha256()
    with file.open("rb") as f:
        for line in f:
            digest.update(line)
            if line.startswith(b'{"in":'):
                data = json.loads(line)
                entry = data.get("str") or data.get("num")
                parent = names[entry["pre"]]
                component = entry["str"] if "str" in entry else str(entry["i"])
                names[data["in"]] = (parent + "." if parent else "") + component
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
            elif line.startswith(b'{"thm":'):
                theorems.add(names[json.loads(line)["thm"]["name"]])
    audit.check(roots <= theorems, f"정리 추출 누락 {roots - theorems}")
    audit.check(axioms <= audit.STANDARD, f"추출 공리 오류 {axioms}")
    # Include private declarations whose module appears inside the name.
    allowed = {audit.NS.split(".")[1], audit.SHARED.split(".")[1]}
    projects = {k for n in names.values() for k in re.findall(r"Papers\.([^.]+)", n)}
    audit.check(projects <= allowed, f"Unexpected project namespaces {projects - allowed}")
    print("진입 정리", len(roots), "추출된 정리", len(theorems), "공리", sorted(axioms), flush=True)
    print("일시 추출 크기", file.stat().st_size, "B", digest.hexdigest(), flush=True)


def main():
    parser = ArgumentParser()
    parser.add_argument("--extra", action="store_true",
                        help="Also use the other bundled independent proof checkers")
    args = parser.parse_args()
    modules, names, _, _ = audit.sources()
    audit.register(modules, names)
    run(["sha256sum", "--quiet", "-c", audit.LOGS / "SOURCES.sha256"])
    prefix = Path(run(["lean", "--print-prefix"], capture_output=True).stdout.strip()) / "bin"
    with TemporaryDirectory(prefix="paper02-check-") as directory:
        dest = Path(directory) / "closure.jsonl"
        with dest.open("w") as output:
            run(["lake", "env", "leanexport", audit.ENTRY, "--", *sorted(names)], stdout=output)
        inspect(dest, set(names))
        run([prefix / "leanchecker-paranoid", "--from-export", dest])
        if args.extra:
            cfg = Path(directory) / "nanoda.json"
            cfg.write_text(json.dumps(dict(
                export_file_path=str(dest), permitted_axioms=sorted(audit.STANDARD),
                unpermitted_axiom_hard_error=True, num_threads=2, nat_extension=True,
                string_extension=True, print_success_message=True, pp_to_stdout=True,
                pp_declars=[audit.NS + "all_results"])))
            for name, flags in [("nanoda_bin", [cfg]), ("lean4lean", ["--import", dest]),
                                ("con-leche", [dest]), ("con-ron", [dest])]:
                print("로컬 검사기", name, flush=True)
                run([prefix / name, *flags])
    print("추출된 증명 전체 검증 통과")


if __name__ == "__main__":
    main()
