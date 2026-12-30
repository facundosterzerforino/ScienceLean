"""Cross-check the public bound DSL against 80-digit Decimal calculations."""
from decimal import Decimal as D, localcontext
import re
from subprocess import PIPE, Popen
from differential import BUILD, IMAGE, ROOT


def reference(op, x):
    if op == 'sqrt':
        return x.sqrt()
    if op == 'exp':
        return x.exp()
    if op == 'log':
        return x.ln()
    # Evaluate at x/16 and apply four double-angle steps, unlike the DSL.
    t = x / 16
    s, c = t, D(1)
    for i in reversed(range(1, 25)):
        s = t - t*t*s / (2*i*(2*i+1))
        c = 1 - t*t*c / (2*i*(2*i-1))
    for _ in range(4):
        s, c = 2*s*c, c*c - s*s
    return s if op == 'sin' else c


def accept(op, x, line):
    match = re.fullmatch(r'(\w+): enclosure \[(-?\d+),(-?\d+)\] \* 1e-9 1', line)
    if not match or match[1] != op:
        return False
    lo, hi = int(match[2]), int(match[3])
    val = reference(op, x) * 10**9
    return 0 <= hi-lo <= 2 and lo <= val <= hi


def main():
    with localcontext() as ctx:
        ctx.prec = 80
        if (accept('sin', D('-1'), 'sin: enclosure [-841470984,-841470983] * 1e-9 1')
                or accept('log', D(1), 'log: enclosure [-2,2] * 1e-9 1')):
            raise SystemExit('oracle accepted a corrupted interval')
        cmd = ['docker', 'run', '--pull=never', '--rm', '-i', '--network', 'none',
               '--cpus', '1', '--memory', '1g', '-v', f'{ROOT}:/src:ro', '-w', '/src',
               '-e', 'ELAN_TOOLCHAIN=stable', IMAGE, '-c', BUILD]
        with Popen(cmd, stdin=PIPE, stdout=PIPE, text=True, encoding='utf-8') as proc:
            if proc.stdin is None or proc.stdout is None:
                raise SystemExit('worker pipes unavailable')
            if proc.stdout.readline().strip() != 'ready':
                raise SystemExit('worker initialization failed')
            count = 0
            for op in ('sqrt', 'log', 'exp', 'sin', 'cos'):
                for i in range(101):
                    x = D(i)/50 - 1
                    if op == 'sqrt':
                        x = D(i) / 10
                    elif op == 'log':
                        x = D('0.5') + D(i)*D('0.015')
                    row = f'science Cross where|bound {op} {x:f} 1 -> 1'
                    proc.stdin.write(row + '\n')
                    proc.stdin.flush()
                    line = proc.stdout.readline().rstrip('\r\n')
                    if not accept(op, x, line):
                        raise SystemExit(f'{row}: {line}; reference {reference(op, x)}')
                    count += 1
            proc.stdin.close()
            if proc.wait(timeout=30):
                raise SystemExit('worker failed')
            print(f'PASS: {count} elementary enclosures; two corrupted intervals rejected')


if __name__ == '__main__':
    main()
