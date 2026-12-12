# Port changes
Sources: plby/lean-proofs `src/latest/UnitFractions/*.lean` (8 files)
and `src/latest/ErdosProblems/Erdos46.lean` (Lean/Mathlib v4.33.0),
fetched 2026-12-11 via GitHub API; original b-mehta/unit-fractions.
Changes: import paths `UnitFractions.*` -> `Solution.UnitFractions.*`;
Port46 imports the two UnitFractions modules directly instead of
`ErdosProblems.Erdos298`, and calls
`UnitFractions.unit_fractions_upper_density` directly where the
original called the one-line wrapper `Erdos298.erdos298`; trailing
alias removed; namespace `Erdos46` -> `Erdos46Port`,
theorem `erdos_46` -> `erdos_46_port`; trailing `#print axioms`
removed. No proof text altered. No license file in source repos
(checked 2026-12-11); original authors retain all rights.
