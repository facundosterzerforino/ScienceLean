"""Independent df recurrence against the actual series-mode DSL, not a proof."""
import re
from subprocess import PIPE, Popen
from differential import IMAGE, BUILD, ROOT
from wald import upper_tail


def check(out, x, df):
    m = re.search(r'point p=\[([0-9.]+),([0-9.]+)\]; band p=\[([0-9.]+),([0-9.]+)\]', out)
    if not m:
        return False
    l, u, a, b = map(float, m.groups())
    q = upper_tail(x, df)
    if not (0 <= a <= l <= u <= b <= 1 and u-l <= 1.00001e-6 and l-1e-12 <= q <= u+1e-12):
        return False
    return all(a-1e-12 <= upper_tail(max(0, x+t), df) <= b+1e-12 for t in (-0.0005, 0.0005))


def main():
    cmd = ['docker', 'run', '--pull=never', '--rm', '-i', '--network', 'none',
           '--cpus', '1', '--memory', '1g', '-v', f'{ROOT}:/src:ro', '-w', '/src',
           '-e', 'ELAN_TOOLCHAIN=stable', IMAGE, '-c', BUILD]
    with Popen(cmd, stdin=PIPE, stdout=PIPE, text=True, encoding='utf-8') as proc:
        if proc.stdin is None or proc.stdout is None or proc.stdout.readline().strip() != 'ready':
            raise SystemExit('worker initialization failed')
        checked = 0
        for df in range(1, 11):
            for x in [i/2 for i in range(80)] + [39.999]:
                model = (f'series:science Grid where|significance_threshold 0.05|table Trial|'
                         f'wald A {x:.3f} df {df} p {upper_tail(x, df):.6f}')
                proc.stdin.write(model+'\n')
                proc.stdin.flush()
                out = proc.stdout.readline().strip()
                if not check(out, x, df) or 'printed p disjoint' in out or 'threshold conflict' in out:
                    raise SystemExit(f'failed {model}: {out}')
                if x == 5 and df == 2:
                    for pattern in (r'point p=\[.*?\]', r'band p=\[.*?\]'):
                        altered = re.sub(pattern, lambda m: m[0].split('[')[0]+'[0.900000,0.900001]', out)
                        if altered == out or check(altered, x, df):
                            raise SystemExit('invalid interval accepted')
                checked += 1
        proc.stdin.close()
        if proc.wait(timeout=30) != 0:
            raise SystemExit('worker failed')
        print(f'PASS: {checked} point and band checks, df 1..10; two corrupted intervals rejected')


if __name__ == '__main__':
    main()
