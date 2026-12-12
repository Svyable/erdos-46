# Erdős Problem 46 — monochromatic unit fractions (Croot)

Unconditional classical formalization (port + corollaries), Palomar-style
package. **Not novel mathematics, not conditional.**

Theorems (exact formal-conjectures statements, main `9c07ad10`):
- `Erdos46.erdos_46` — monochromatic reciprocal-sum-1 set, elements ≥ 2
- `Erdos46.erdos_46.variants.infinitely_many_disjoint` — infinitely many disjoint such sets
- `Erdos46.erdos_46.variants.positive_rat` — monochromatic reciprocal sum any `q > 0`

Croot (2003). Lean proof by Bhavik Mehta / Thomas Bloom, ported in
`Solution/UnitFractions/` + `Solution/Port46.lean` (plby/lean-proofs
`src/latest`, v4.33.0; no license file in source repos — original
authors retain all rights). Variants derived in `Solution.lean`
(recolouring trick; scaling + pigeonhole). No Palomar entry for 46 in
the full scan of 2026-12-11 (2,580 entries; 461/462 are different).
Palomar submission is Sven's click.
