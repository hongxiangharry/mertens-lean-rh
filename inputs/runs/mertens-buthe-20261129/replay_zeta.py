import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import sys

base = Path(__file__).resolve().parent
zeta = base / 'zeta-1e4'
out = base / 'zeta-replay-436'
pattern = re.compile(r'^(?:(?:public|private|meta|all) )*import (?:all )?([\w.]+)', re.M)


def make_env(out_dir=out):
    environment = dict(os.environ)
    existing = environment.get('LEAN_PATH', '')
    environment['LEAN_PATH'] = (str(out_dir) + os.pathsep + existing) if existing else str(out_dir)
    return environment


def main(argv=None):
    argv = sys.argv[1:] if argv is None else list(argv)
    pnt = Path(argv[0]) if len(argv) > 0 else base / 'PrimeNumberTheoremAnd'
    out.mkdir(exist_ok=True)
    environment = make_env(out)
    lean = os.environ.get('MERTENS_LEAN_BIN', 'lean')
    sources = {}
    imports = {}

    def find(module):
        if module in imports:
            return True
        relative = Path(*module.split('.')).with_suffix('.lean')
        root = next((root for root in (zeta, pnt, base / 'LeanArchitect') if (root / relative).is_file()), None)
        if root is None:
            return False
        file = root / relative
        sources[module] = (root, file)
        imports[module] = {dep for dep in pattern.findall(file.read_text()) if find(dep)}
        return True

    def build(module):
        root, source = sources[module]
        target = out / Path(*module.split('.')).with_suffix('.olean')
        if target.is_file() and target.stat().st_mtime >= source.stat().st_mtime:
            return module, True, ''
        target.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run([lean, '--root=' + str(root), '-o', str(target), str(source)],
                                cwd=root, env=environment, capture_output=True, text=True)
        if result.returncode:
            for p in target.parent.glob(target.stem + '.olean*'):
                p.unlink()
        return module, result.returncode == 0, result.stdout + result.stderr

    for requested in argv[1:] or ['Zeta.Zeros.BuildCerts']:
        if not find(requested):
            raise SystemExit(f'Missing source for {requested}')
    print(f'{len(imports)} source modules', flush=True)
    done = set()
    pending = set(imports)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        jobs = {}
        while pending or jobs:
            for module in sorted(pending):
                if len(jobs) >= 4:
                    break
                if imports[module] <= done:
                    jobs[pool.submit(build, module)] = module
                    pending.remove(module)
            if not jobs:
                raise SystemExit('Missing dependencies')
            for job in concurrent.futures.wait(jobs, return_when=concurrent.futures.FIRST_COMPLETED).done:
                module, ok, message = job.result()
                jobs.pop(job)
                if not ok:
                    print(module, message, flush=True)
                    raise SystemExit(1)
                done.add(module)
                if len(done) % 20 == 0:
                    print(f'{len(done)} built', flush=True)
    print(f'{len(done)} built', flush=True)


if __name__ == '__main__':
    main()
