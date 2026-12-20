"""Census of Paper02 source declarations, kernel objects, and proof dependencies."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
LOGS = ROOT / "Logs/Paper02"
NS = "Papers.Paper02."
SHARED = "Papers.Shared."
LIB = NS + "Shared."
ENTRY = NS + "Main"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|admit|sorryAx|axiom|unsafe|opaque|native_decide|megatheorem"
    r"|megatheorem_corollary|set_option|extern|implemented_by)\b")
CLAIMS = ("theorem12 mainPartI mainPartII theorem13 theorem14 theorem71 "
          "lemma31 lemma32 lemma33 lemma41 lemma51 all_theorems all_results").split()
FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true", "-Dwarn.sorry=true"]


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def source(module):
    return Path(*module.split(".")).with_suffix(".lean")


def sources():
    modules = {}
    names = {}
    kinds = {}
    lines = {}

    def visit(m):
        if m in modules:
            return
        check(m.startswith((NS, SHARED)), "허용 범위 밖의 import " + m)
        f = ROOT / source(m)
        s = f.read_text()
        bad = FORBIDDEN.search(s)
        check(not bad, f"{f} 검토 필요 {bad}")
        imports = re.findall(r"^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)", s, re.M)
        modules[m] = imports
        for d in imports:
            if d.startswith(("Mathlib.", "Lean.", "Std.", "Batteries.")):
                continue
            if m.startswith(SHARED):
                check(d.startswith(SHARED), m + " 공용 역참조 " + d)
            if m.startswith(LIB):
                check(d.startswith((SHARED, LIB)), m + " 공용 역참조 " + d)
            visit(d)
        ns = []
        for no, line in enumerate(s.splitlines(), 1):
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            if line.startswith("end ") and ns and line.split()[1] == ns[-1]:
                ns.pop()
            a = re.match(r"^(?:@\[.*?\] )?(theorem|lemma|instance) (\S+)", line)
            if a:
                n = ".".join(ns + [a[2]])
                check(n not in names, "중복 선언 " + n)
                names[n] = m
                kinds[n] = a[1]
                lines[n] = no

    visit(ENTRY)
    files = {".".join(f.relative_to(ROOT).with_suffix("").parts)
             for f in (ROOT / "Papers/Paper02").rglob("*.lean")}
    check(files == {m for m in modules if m.startswith(NS)}, f"빌드 누락 {files-modules.keys()}")
    check(names, "정리 없음")
    return modules, names, kinds, lines


def register(modules, names, update=False):
    for base, path in ((NS, "Audit.lean"), (SHARED, "SharedAudit.lean")):
        audit = HERE / path
        if not audit.exists() and update:
            audit.write_text(f"import {ENTRY}\n\n")
        current = re.findall(r"^#print axioms (\S+)", audit.read_text(), re.M)
        selected = [n for n in names if names[n].startswith(base)]
        check(len(current) == len(set(current)), f"{path} 감사 중복")
        check(set(current) <= set(selected), f"{path} 기존 선언 변경 {set(current)-set(selected)}")
        if update:
            with audit.open("a") as out:
                for n in selected:
                    if n not in current:
                        print("#print axioms " + n, file=out)
                        current.append(n)
        check(set(selected) == set(current), f"{path} 감사 누락 {set(selected)-set(current)}")
    kernel = HERE / "Kernel.lean"
    imports = "".join("import all " + m + "\n" for m in sorted(modules))
    pattern = r"(?<=-- Project modules\n).*?(?=-- End project modules)"
    if update:
        kernel.write_text(re.sub(pattern, imports, kernel.read_text(), flags=re.S))
    check(re.search(pattern, kernel.read_text(), re.S)[0] == imports, "Kernel.lean 모듈 목록 불일치")


def reports(raw, expected):
    rows = re.findall(r"'([^\s]+)' (?:depends on axioms:\s*\[([^\]]*)\]"
                      r"|does not depend on any axioms)", raw)
    by_name = {n: tuple(re.findall(r"[^,\s]+", a)) for n, a in rows}
    check(len(rows) == len(by_name), "실제 공리 출력 중복")
    check(set(expected) == by_name.keys(), f"공리 대상 불일치 {set(expected) ^ by_name.keys()}")
    for n, axioms in by_name.items():
        check(set(axioms) <= STANDARD, f"허용 범위 밖의 공리 {n} {axioms}")
    return by_name


def kernel(raw, modules, names):
    seen = set()
    checked = set()
    owner, direct, tags = {}, {}, {}
    for line in raw.splitlines():
        if line.startswith("CLOSED|"):
            checked.add(line.split("|")[1])
        elif line.startswith("DUPLICATE|"):
            _, m, n = line.split("|")
            check(n not in names and re.search(r"\.eq_\d+$", n), "커널 중복 " + n)
        elif line.startswith("MODULE|"):
            seen.add(line.split("|")[1])
        else:
            check(line.startswith("ITEM|"), f"감사 출력 검토 {line}")
            _, m, n, tag, ty, body = line.split("|")
            check(n not in owner, "커널 이름 중복 " + n)
            owner[n], tags[n] = m, tag
            direct[n] = set(ty.split()) | set(body.split())
    check(seen == modules.keys(), f"커널 모듈 불일치 {seen ^ modules.keys()}")
    check(checked == {NS + n for n in CLAIMS}, "최종 명제 불일치")
    for n, m in names.items():
        check(owner.get(n) == m and tags[n] == "proof", f"소스와 커널 이름 불일치 {n}")
    for n, refs in direct.items():
        check(refs <= owner.keys(), f"미확인 참조 {n} {refs-owner.keys()}")
        if owner[n].startswith(SHARED):
            check(all(owner[k].startswith(SHARED) for k in refs), "공용 역참조 " + n)
        if owner[n].startswith(LIB):
            check(all(owner[k].startswith((LIB, SHARED)) for k in refs), "공용 역참조 " + n)
        if tags[n] == "proof" and n not in names:
            check(re.search(r"\.(eq_\d+|inj|injEq|sizeOf_spec|congr_simp)$", n),
                  "명명된 정리 감사 누락 여부 확인 " + n)

    def closure(n):
        todo, done = [n], set()
        while todo:
            d = todo.pop()
            if d not in done:
                done.add(d)
                todo.extend(direct[d] - done)
        return done

    deps = {n: closure(n) for n in names}
    roots = {NS + n for n in CLAIMS}
    for n in roots:
        for d in (roots & deps[n]) - {n}:
            check(n not in deps[d], f"상호 의존 {n} {d}")
    required = {
        "all_results": "theorem12 theorem13 theorem14 theorem71 lemma31 lemma32 lemma33 lemma41 lemma51",
        "all_theorems": "theorem12 theorem13 theorem14 theorem71",
        "theorem12": "theorem13 theorem71 mainPartI_of_local mainPartII_of_sharp",
        "mainPartI": "theorem13 LocalAt.global",
        "mainPartII": "theorem71 SharpAt.nonpacking",
        "theorem13": "local_at_constant lemma31 Good.finish Prepared.finish FractionalLE.exact",
        "theorem14": "polynomial_process Survival.step balance matrix_outcome Prepared.finish",
        "theorem71": "Sharp.reject_packing Sharp.dense_example Sharp.saturate Trials.without_replacement",
        "lemma31": "Good.step balance matrix_outcome Trials.refresh_one Masks.play_pair",
        "lemma32": "Good.finish Prepared.finish",
        "lemma33": "balance doubly_of_cuts",
        "lemma41": ("matrix_outcome tolerance_uniform Tests.good_prob Trials.shared_freeze "
                    "deviation_bound Tests.measured_cell Trials.measured_change "
                    "Trials.indepFun_of_reads Trials.independent_trials Trials.Criterion.local_failure"),
        "lemma51": "deviation_bound Trials.mgf",
        "partial_step": "lemma31 partialGood_iff placed_of_partial",
        "partial_finish": "lemma32 partialGood_iff placed_of_partial",
        "observed_deviation_after": "measured_deviation_after Trials.observation_cond Trials.observed_joint",
        "observed_round": "round_outcome trialsFor_iff_rates Trials.observed_mean Trials.observed_mass",
        "lemma41_uniform": ("uniform_rates outcome_of_selection trialsFor_iff_rates "
                            "Tests.conditional_fourth_rate Tests.good_prob Trials.shared_freeze "
                            "Tests.measured_cell Tests.unconditioned_fourth_rate "
                            "Tests.fourth_conditioning_rate"),
    }
    for root, required_names in required.items():
        for name in required_names.split():
            check(NS + name in deps[NS + root], f"예상한 핵심 의존성 누락 {root} {name}")
    for root in ("theorem13", "theorem14"):
        check(SHARED + "sauer_spencer" in deps[NS + root], root + " 저차수 경로 누락")
    for root in ("theorem14", "theorem71"):
        check(not (roots - {NS + root}) & deps[NS + root], root + " 다른 주정리 참조")
    print(f"커널 객체 {len(owner)}개, 닫힌 명제 {len(checked)}개, 타입·본문과 모듈 출처 대조 통과")
    return deps


def save_index(dest, modules, names, kinds, lines, axioms, deps):
    (dest / "modules.json").write_text(json.dumps(modules, indent=1) + "\n")
    (dest / "dependencies.log").write_text("".join(
        f"P02|{n}|{' '.join(sorted(deps[n]))}\n" for n in sorted(names)))
    rows = []
    for n, m in sorted(names.items()):
        rows.append(f"{m}\t{n}\t{len(deps[n])}\t{kinds[n]}\t{lines[n]}\t"
                    f"{','.join(axioms[n]) or '∅'}\t{int(n in deps[NS+'all_results'])}\n")
    (dest / "index.tsv").write_text("".join(rows))
    (dest / "roots.json").write_text(json.dumps({
        n: {"axioms": axioms[NS+n], "project_refs": len(deps[NS+n]),
            "named_proofs": sorted(deps[NS+n] & names.keys())}
        for n in CLAIMS}, indent=1) + "\n")
    targets = [source(m) for m in sorted(modules)]
    for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        targets.append(Path(p))
    for ext in ("*.lean", "*.py"):
        targets.extend(p.relative_to(ROOT) for p in sorted(HERE.glob(ext)))
    (dest / "SOURCES.sha256").write_text("".join(
        f"{sha256((ROOT/p).read_bytes()).hexdigest()}  {p}\n" for p in targets))


def execute(cmd, logfile, *, cwd=ROOT, env=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    logfile.write_text(proc.stdout)
    if proc.returncode:
        print(proc.stdout[-4800:])
        sys.exit(proc.returncode)
    return proc.stdout


def validate(run, root, dest, data, env=None):
    modules, names, kinds, lines = data
    axioms = {}
    for base, file, name in ((NS, "Audit", "axioms"), (SHARED, "SharedAudit", "shared-axioms")):
        out = execute([*run, f"Scripts/Paper02/{file}.lean"], dest / (name+".log"), cwd=root, env=env)
        these = {n for n in names if names[n].startswith(base)}
        axioms.update(reports(out, these))
        print(f"{file} 공리 검사 통과 {len(these)}개", flush=True)
    for file, name in (("Expanded", "expanded"), ("Check", "types"), ("Kernel", "kernel")):
        out = execute([*run, f"Scripts/Paper02/{file}.lean"], dest / (name+".log"), cwd=root, env=env)
        if file == "Check":
            check(NS + "all_results" in out, "결합 정리 출력 누락")
        print(file + " 통과", flush=True)
    deps = kernel(out, modules, names)
    save_index(dest, modules, names, kinds, lines, axioms, deps)
    print("전이 공리", Counter(axioms.values()), flush=True)
    return axioms, deps


def main():
    parser = ArgumentParser()
    parser.add_argument("--register", action="store_true", help="Add new checks, retaining every prior check")
    opts = parser.parse_args()
    LOGS.mkdir(parents=True, exist_ok=True)
    data = sources()
    modules, names, kinds, _ = data
    register(modules, names, opts.register)
    print("프로젝트 모듈", len(modules), "Paper02", Counter(
        kinds[n] for n in names if names[n].startswith(NS)), flush=True)
    log = execute(["lake", "build", ENTRY], LOGS / "build.log")
    print(log.strip().splitlines()[-1], flush=True)
    validate(["lake", "env", "lean", *FLAGS], ROOT, LOGS, data)


if __name__ == "__main__":
    main()
