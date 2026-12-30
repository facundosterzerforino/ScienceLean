"""Offline numeric cross-check of the public Wald DSL; not a formal proof."""
import math
import re
from subprocess import PIPE, Popen
from differential import IMAGE, BUILD, ROOT


def upper_tail(x, df):
    # Start at df=1 or 2, recur upward. No lower-gamma series here.
    z = x / 2
    a = 0.5 if df % 2 else 1.0
    p = math.erfc(math.sqrt(z)) if df % 2 else math.exp(-z)
    while a < df/2:
        p += math.exp(-z)*z**a/math.gamma(a+1)
        a += 1
    return p


def main():
    cmd = ['docker', 'run', '--pull=never', '--rm', '-i', '--network', 'none',
           '--cpus', '1', '--memory', '1g', '-v', f'{ROOT}:/src:ro', '-w', '/src',
           '-e', 'ELAN_TOOLCHAIN=stable', IMAGE, '-c', BUILD]
    with Popen(cmd, stdin=PIPE, stdout=PIPE, text=True, encoding='utf-8') as proc:
        if proc.stdout is None or proc.stdin is None or proc.stdout.readline().strip() != 'ready':
            raise SystemExit('worker initialization failed')
        checked = 0
        for df in range(1, 11):
            for i in range(81):
                x = i/2
                expected = upper_tail(x, df)
                model = (f'science Trial where|significance_threshold 0.05|table Test|'
                         f'wald A {x:.3f} df {df} p {expected:.6f}')
                proc.stdin.write(model+'\n')
                proc.stdin.flush()
                out = proc.stdout.readline().strip()
                q = re.search(r'approx p=([01]\.\d{3})', out)
                if (not q or abs(float(q[1])-expected) > 0.000500001
                        or 'threshold consistent' not in out or 'numeric mismatch' in out):
                    raise SystemExit(f'failed {model}: {out}')
                checked += 1
        proc.stdin.close()
        if proc.wait(timeout=30) != 0:
            raise SystemExit('worker failed')
        print(f'PASS: {checked} Wald diagnostics vs erfc/exponential recurrence')


if __name__ == '__main__':
    main()
