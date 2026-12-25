"""Replay the finite computations supporting the written proof."""

# Standard Library
import argparse
import os
import re
import subprocess
import sys
from collections import Counter
from math import comb, gcd
from pathlib import Path

EVIDENCE = Path(__file__).resolve().parent
CLOCK_LINE = re.compile(r"^(?:\d{4}-\d\d-\d\dT\d\d:|(?:real|user|sys)\s)")


def output_lines(path):
    return [
        line.rstrip()
        for line in path.read_text().splitlines()
        if line and not CLOCK_LINE.match(line)
    ]


def compare(actual, reference):
    observed = output_lines(actual)
    expected = output_lines(reference)
    if observed != expected:
        raise ValueError(f"Output differs from {reference}: see {actual}")
    print(f"{reference.name}: matched {len(observed)} lines", flush=True)


def check_small_starts():
    """Test every block left by step 6 of the small-start proof."""
    ceiling = 2102
    factors = [Counter() for _ in range(ceiling + 1)]
    for prime in range(2, ceiling + 1):
        if factors[prime]:
            continue
        power = prime
        while power <= ceiling:
            for n in range(power, ceiling + 1, power):
                factors[n][prime] += 1
            power *= prime

    members = [(n, factors[n]) for n in range(4, ceiling + 1) if n not in factors[n]]
    hits = []
    checked = 0
    for i, (first, initial) in enumerate(members):
        exponents = initial.copy()
        for last, extra in members[i + 1 :]:
            exponents.update(extra)
            exponent = gcd(*exponents.values())
            checked += 1
            if exponent > 1:
                hits.append((first, last, exponent))
    if checked != comb(len(members), 2) or hits != [(4, 9, 3), (14, 21, 2)]:
        raise ValueError(f"Unexpected small-start result: {checked}, {hits}")
    print(f"All {checked:,} blocks through {ceiling}: {hits}", flush=True)


def replay(outdir):
    check_small_starts()
    phase4 = EVIDENCE / "phase4"
    phase5 = EVIDENCE / "phase5" / "check"
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / "logs").mkdir(exist_ok=True)

    def check(commands, name, reference):
        actual = outdir / name
        with actual.open("w") as stream:
            for args in commands:
                subprocess.run(args, cwd=outdir, env=env, stdout=stream, check=True)
        compare(actual, reference / "logs" / name)

    for name, source in [("brute", phase4), ("geom", phase5), ("exact", phase5)]:
        subprocess.run(
            ["cc", "-O2", source / "code" / f"{name}.c", "-o", outdir / name],
            check=True,
        )

    check(
        [[sys.executable, phase4 / "code/thma.py", outdir / "thma.log"]],
        "thma_console.log",
        phase4,
    )
    compare(outdir / "thma.log", phase4 / "logs/thma.log")
    check([[outdir / "brute", "10000000"]], "brute_1e7.log", phase4)
    for name in ["k_table", "tail", "count_bound", "size_bound", "expo_bound"]:
        check([[sys.executable, phase5 / "code" / f"{name}.py"]], f"{name}.log", phase5)
    check(
        ([outdir / "geom", "-k", str(k)] for k in range(24, 64)),
        "geom_24_63.log",
        phase5,
    )
    check(
        (
            [outdir / "exact", "-k", str(k), "-a", "1", "-q", "400"]
            for k in range(4, 24)
        ),
        "exact_unfiltered.log",
        phase5,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "-o",
        "--outdir",
        required=True,
        type=Path,
        help="directory for executables and reproduced tables",
    )
    replay(parser.parse_args().outdir.resolve())
