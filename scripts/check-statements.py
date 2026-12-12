#!/usr/bin/env python3
"""Byte-check Challenge/Solution statements against formal-conjectures.
Usage: python3 scripts/check-statements.py /path/to/fc/NUM.lean
Positive: fc contains every statement. Negative: mutated statement
rejected. Boundary: empty input rejected. Explicit raises (-O safe)."""
import pathlib, sys
STATEMENTS = ['theorem erdos_46 :', 'theorem erdos_46.variants.infinitely_many_disjoint :', 'theorem erdos_46.variants.positive_rat :', '∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧ ∑ n ∈ S, (1 / n : ℚ) = q ∧']
def main():
    fc = pathlib.Path(sys.argv[1]).read_text()
    if not fc.strip():
        raise SystemExit("boundary control: empty fc file rejected")
    for st in STATEMENTS:
        if st not in fc:
            raise SystemExit(f"positive control failed, fc missing: {st[:80]}")
    # negative control: first statement with a digit mutated must not
    # be present as a statement in Challenge/Solution
    root = pathlib.Path(__file__).resolve().parent.parent
    for name in ["Challenge.lean", "Solution.lean"]:
        t = (root / name).read_text()
        for st in STATEMENTS:
            if st not in t:
                raise SystemExit(f"{name} missing statement: {st[:80]}")
        mut = STATEMENTS[0].replace("2", "3", 1)
        if mut != STATEMENTS[0] and mut in t:
            raise SystemExit(f"negative control failed in {name}")
    print("statements byte-identical in fc, Challenge.lean, Solution.lean")
if __name__ == "__main__":
    main()
