/-
  Erdős Problem 46 — Challenge (Palomar-style package).
  Statements copied from formal-conjectures
  `FormalConjectures/ErdosProblems/46.lean` (main 9c07ad10, fetched
  2026-12-11), where they are still `sorry`. `erdos_46` carries a
  formal_proof link there; the two variants have no link.
  Full Palomar scan 2026-12-11 (2,580 entries): no entry for 46
  (461/462 entries are different problems).
  Classical formalization/port plus corollaries — not new mathematics.
-/
import Mathlib

namespace Erdos46

theorem erdos_46 :
    -- For any finite colouring of the integers
    ∀ (𝓒 : ℕ → ℕ), (Set.range 𝓒).Finite →
      -- there are integers `2 ≤ n₁ < ⋯ < n_k`
      ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧
        -- whose reciprocals sum to `1`
        ∑ n ∈ S, (1 / n : ℚ) = 1 ∧
        -- and which all have the same colour
        (𝓒 '' (S : Set ℕ)).Subsingleton := by
  sorry

theorem erdos_46.variants.infinitely_many_disjoint :
    ∀ (𝓒 : ℕ → ℕ), (Set.range 𝓒).Finite →
      ∃ S : ℕ → Finset ℕ, (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        ∀ i, (∀ n ∈ S i, 2 ≤ n) ∧ ∑ n ∈ S i, (1 / n : ℚ) = 1 ∧
          (𝓒 '' (S i : Set ℕ)).Subsingleton := by
  sorry

theorem erdos_46.variants.positive_rat :
    ∀ (𝓒 : ℕ → ℕ), (Set.range 𝓒).Finite → ∀ q : ℚ, 0 < q →
      ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧ ∑ n ∈ S, (1 / n : ℚ) = q ∧
        (𝓒 '' (S : Set ℕ)).Subsingleton := by
  sorry

end Erdos46
