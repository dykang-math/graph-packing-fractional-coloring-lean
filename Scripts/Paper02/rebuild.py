"""Check an isolated source copy with pinned third-party artifacts only.

Run audit.py first. The isolated build uses the selected source modules and
excludes the project build products. Temporary files stay on this machine.
"""

from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import audit


def get(args):
    return subprocess.run(args, cwd=audit.ROOT, check=True, text=True, capture_output=True).stdout.strip()


def pinned_path(dest):
    entries = get(["lake", "env", "printenv", "LEAN_PATH"]).split(os.pathsep)
    old = (audit.ROOT / ".lake/build/lib/lean").resolve()
    entries = [Path(p).resolve() for p in entries if p and Path(p).resolve() != old]
    for path in entries:
        audit.check(not (path / "Papers").exists(), f"프로젝트 결과물이 들어 있는 경로 {path}")
    return {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [dest] + entries))}


def copy_source(tmp, modules):
    manifest = (audit.LOGS / "SOURCES.sha256").read_text().splitlines()
    expected = {audit.source(m).as_posix() for m in modules}
    for row in manifest:
        digest, name = row.split("  ", 1)
        src = audit.ROOT / name
        audit.check(sha256(src.read_bytes()).hexdigest() == digest, f"감사 후 파일 변경 {name}")
        if name in expected or (name.startswith("Scripts/Paper02/") and name.endswith(".lean")):
            dst = tmp / name
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
            audit.check(sha256(dst.read_bytes()).hexdigest() == digest, f"복사 검증 실패 {name}")
            expected.discard(name)
    audit.check(not expected, f"소스 누락 {expected}")
    audit.check(not list(tmp.rglob("*.olean*")), "격리 경로에 기존 결과물이 있음")
    # Reject any unrelated source tree, even if it is empty.
    allowed = {audit.NS.split(".")[1], audit.SHARED.split(".")[1]}
    audit.check({p.name for p in (tmp / "Papers").iterdir()} == allowed,
                "Unexpected project tree in isolated build")
    actual = {p.relative_to(tmp) for p in (tmp / "Papers").rglob("*") if p.is_file()}
    audit.check(actual == {audit.source(m) for m in modules}, "Unexpected project files")
    print(f"격리한 소스 {len(modules)}개, 기존 Papers 경로 제외", flush=True)


def rebuild(tmp, jobs, dest, data, lean, env):
    modules, names, _, _ = data
    copy_source(tmp, modules)
    cmd = [lean, "-j2", *audit.FLAGS]

    def build(module):
        path = audit.source(module)
        obj = path.with_suffix(".olean")
        proc = subprocess.run([*cmd, "-o", obj, path], cwd=tmp, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        audit.check(not proc.returncode and (tmp / obj).is_file(),
                    f"재빌드 실패 {module}\n{proc.stdout}")
        return proc.stdout

    local = {m: [d for d in imports if d in modules] for m, imports in modules.items()}
    graph = TopologicalSorter(local)
    graph.prepare()
    count = 0
    ready, running = [], {}
    log = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            ready.extend(sorted(graph.get_ready()))
            while ready and len(running) < jobs:
                m = ready.pop()
                running[pool.submit(build, m)] = m
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                text = future.result()
                m = running.pop(future)
                graph.done(m)
                log.append(f"{m} OK\n{text}")
                count += 1
                if count % 25 == 0 or count == len(modules):
                    print(f"격리 재빌드 {count}/{len(modules)}", flush=True)
    audit.check(count == len(modules), "격리 재검증 수 불일치")
    (dest / "build.log").write_text("".join(log))
    print("격리 경로 크기", get(["du", "-sB1", tmp]).split()[0], "B", flush=True)
    axioms, deps = audit.validate(cmd, tmp, dest, data, env)
    for name in ["SOURCES.sha256", "index.tsv", "dependencies.log", "modules.json",
                 "roots.json", "axioms.log", "shared-axioms.log"]:
        audit.check((dest / name).read_bytes() == (audit.LOGS / name).read_bytes(),
                    f"기존 검사와 격리 검사 불일치 {name}")
    audit.check(deps.keys() == names.keys() == axioms.keys(), "재검증 누락")
    print("기존 검사와 소스 목록, 공리, 타입·본문 의존성 일치", len(names), flush=True)


def main():
    parser = ArgumentParser()
    parser.add_argument("-j", "--jobs", type=int, default=3)
    args = parser.parse_args()
    audit.check(args.jobs >= 1, "작업 수 오류")
    data = audit.sources()
    audit.register(*data[:2])
    dest = audit.LOGS / "isolated"
    dest.mkdir(exist_ok=True)
    lean = Path(get(["lean", "--print-prefix"])) / "bin/lean"
    with TemporaryDirectory(prefix="paper02-isolated-") as directory:
        tmp = Path(directory)
        rebuild(tmp, args.jobs, dest, data, lean, pinned_path(tmp))


if __name__ == "__main__":
    main()
