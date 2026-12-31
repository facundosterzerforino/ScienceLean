"""Stream generated models into a pinned, offline Lean worker. No third-party Python packages."""
import argparse
from fractions import Fraction
from pathlib import Path
from random import Random
from subprocess import PIPE, Popen
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
IMAGE = 'leanprovercommunity/lean4@sha256:d61f7052fa82e7e726db46984ef4f11c84525eabd4a8d1d20ba80f1ccee34018'
BUILD = 'set -eu\nexport LEAN_PATH=/tmp\nfor f in Network Statistics Bounds Conservation Laws Discovery Quantities Elementary Symbolic PaperStats ChiSquare Paper Language; do lean -o /tmp/$f.olean $f.lean; done\nlean --run benchmark/Worker.lean'


def dec(n):
    return ('-' if n < 0 else '') + f'{abs(n)//100}.{abs(n)%100:02}'


def case(r, i):
    n, m, k = [r.randint(-10**7, 10**7) for _ in range(3)]
    m = m or 1
    x, y, z = (Fraction(a, 100) for a in (n, m, k))
    choices = [('V','*','A','W',x*y), ('J','/','s','W',x/y),
               ('m','+','m','m',x+y), ('kg','-','kg','kg',x-y),
               ('N','*','m','J',x*y), ('m','/','s','m/s',x/y),
               ('m/s','*','s','m',x*y), ('m','*','m','m²',x*y)]
    a, op, b, u, v = r.choice(choices)
    rows = [f'input a := {dec(n)} {a}', f'input b := {dec(m)} {b}', f'derive v := a {op} b']
    kind = i % 7
    result = [f'v = {v} {u}']
    if kind == 0:
        rows.append('derive invalid := v / zero')
        rows.append('input zero := 0 1')
        result = ['ERROR division by zero']
    elif kind == 1:
        rows.append('observe v := 3 A ± 1 A')
        result = ['ERROR observation unit mismatch']
    elif kind == 2:
        rows.extend([f'input c := {dec(k)} s', 'derive total := v * c', 'derive back := total / c'])
        if not z:
            result = ['ERROR division by zero']
        else:
            out = {'W':'J','J':'kg^1·m^2·s^-1','m':'m^1·s^1','kg':'kg^1·s^1',
                   'm/s':'m','m²':'m^2·s^1'}[u]
            result.extend([f'total = {v*z} {out}', f'back = {v} {u}'])
    elif kind == 3:
        s, t = r.randint(1, 10000), r.randint(1, 10000)
        for reading, sigma in [(n,s), (k,t)]:
            rows.append(f'normal v := {dec(reading)} {u} sigma {sigma} {u}')
            verdict = 'within' if abs(v-Fraction(reading,100)) <= 2*sigma else 'outside'
            result.append(f'v: {verdict} 2 sigma')
        mean = (x*t*t + z*s*s)/(s*s+t*t)
        chi = ((x-v)/s)**2 + ((z-v)/t)**2
        result.append(f'v: n=2 weighted mean={mean} {u}; chi-square={chi}')
    else:
        radius = max(0, int(abs(v-z)*100) + kind - 5)
        rows.append(f'observe v := {dec(k)} {u} ± {dec(radius)} {u}')
        result.append('v: within' if abs(v-z) <= Fraction(radius,100) else 'v: outside')
    # Preserve the reporting order of replicated normal readings.
    declarations = rows[:3]
    r.shuffle(declarations)
    rows[:3] = declarations
    return '|'.join(['science Random where'] + rows), '|'.join(result)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--seed', type=int, default=104729)
    parser.add_argument('--seconds', type=int, default=0)
    args = parser.parse_args()
    if not 0 <= args.seconds <= 7200:
        parser.error('duration must be 0..7200 seconds')
    cmd = ['docker','run','--rm','-i','--network','none','--cpus','1','--memory','1g',
           '-v',f'{ROOT}:/src:ro','-w','/src','-e','ELAN_TOOLCHAIN=stable',IMAGE,'-c',BUILD]
    with Popen(cmd, stdin=PIPE, stdout=PIPE, text=True, encoding='utf-8') as proc:
        assert proc.stdin is not None and proc.stdout is not None
        if proc.stdout.readline().strip() != 'ready':
            raise SystemExit('Lean worker initialization failed')
        start = monotonic()
        deadline = start + args.seconds
        progress = start + 60
        i = 0
        while i < 100 or monotonic() < deadline:
            seed = args.seed + i
            row, expected = case(Random(seed), seed)
            proc.stdin.write(row+'\n')
            proc.stdin.flush()
            got = proc.stdout.readline().rstrip('\r\n')
            if got != expected:
                raise SystemExit(f'seed {seed}: {row}\nexpected: {expected}\nactual: {got}')
            i += 1
            if monotonic() >= progress:
                print(f'{i} models passed at {monotonic()-start:.1f}s', flush=True)
                progress += 60
        proc.stdin.close()
        if proc.wait(timeout=30) != 0:
            raise SystemExit('worker failed')
        print(f'PASS: {i} models, first seed {args.seed}, {monotonic()-start:.1f}s')


if __name__ == '__main__':
    main()
