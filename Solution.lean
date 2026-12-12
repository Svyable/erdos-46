/-
  Erdős Problem 46 — Solution. Croot (2003): every finite colouring of
  ℕ has a monochromatic set of integers ≥ 2 whose reciprocals sum to 1;
  moreover infinitely many pairwise disjoint such sets, and a
  monochromatic set with reciprocal sum any positive rational.
  Lean formalization by Bhavik Mehta / Thomas Bloom
  (b-mehta/unit-fractions), ported in Solution/UnitFractions/ and
  Solution/Port46.lean (plby/lean-proofs src/latest, v4.33.0).
  New steps here: fc-form main theorem from the ported form;
  disjointness by recolouring used elements with unique colours
  (a monochromatic set meeting the used set would be a singleton
  {n}, n ≥ 2, reciprocal sum ≠ 1) + dependent choice;
  positive_rat by scaling n ↦ b·n, pigeonholing colours over the
  disjoint family, and unioning a = q.num copies of sum 1/q.den.
  Classical formalization/port plus corollaries — not new mathematics.
-/
import Solution.Port46

namespace Erdos46

theorem erdos_46 :
    ∀ (𝓒 : ℕ → ℕ), (Set.range 𝓒).Finite →
      ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧
        ∑ n ∈ S, (1 / n : ℚ) = 1 ∧
        (𝓒 '' (S : Set ℕ)).Subsingleton := by
  intro 𝓒 h𝓒
  classical
  haveI := h𝓒.fintype
  obtain ⟨S, hS2, hSsum, a, ha⟩ := Erdos46Port.erdos_46_port
    (α := Set.range 𝓒) (fun z => ⟨𝓒 z.toNat, ⟨z.toNat, rfl⟩⟩)
  refine ⟨S, hS2, hSsum, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hxS : x ∈ S := by exact_mod_cast hx
  have hyS : y ∈ S := by exact_mod_cast hy
  have h1 := ha x hxS
  have h2 := ha y hyS
  simp only [Int.toNat_natCast] at h1 h2
  exact (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm

lemma exists_disjoint_from (𝓒 : ℕ → ℕ) (h𝓒 : (Set.range 𝓒).Finite) (T : Finset ℕ) :
    ∃ S : Finset ℕ, Disjoint S T ∧ (∀ n ∈ S, 2 ≤ n) ∧
      ∑ n ∈ S, (1 / n : ℚ) = 1 ∧ (𝓒 '' (S : Set ℕ)).Subsingleton := by
  classical
  -- recolour: elements of T get unique second components
  let 𝓒' : ℕ → ℕ := fun n => Nat.pair (𝓒 n) (if n ∈ T then n + 1 else 0)
  have hfin : (Set.range 𝓒').Finite := by
    apply Set.Finite.subset (s := (fun p : ℕ × ℕ => Nat.pair p.1 p.2) ''
      (Set.range 𝓒 ×ˢ (insert 0 (↑(T.image (· + 1)) : Set ℕ))))
    · exact Set.Finite.image _ (h𝓒.prod (Set.finite_insert.mpr (Finset.finite_toSet _)))
    · rintro _ ⟨n, rfl⟩
      refine ⟨(𝓒 n, if n ∈ T then n + 1 else 0), ⟨⟨n, rfl⟩, ?_⟩, rfl⟩
      by_cases hn : n ∈ T
      · simp [hn]
      · simp [hn]
  obtain ⟨S, hS2, hSsum, hSmono⟩ := erdos_46 𝓒' hfin
  refine ⟨S, ?_, hS2, hSsum, ?_⟩
  · -- S ∩ T = ∅
    rw [Finset.disjoint_left]
    intro n hnS hnT
    -- every m ∈ S equals n
    have hSeq : ∀ m ∈ S, m = n := by
      intro m hmS
      have hcol : 𝓒' m = 𝓒' n :=
        hSmono ⟨m, by exact_mod_cast hmS, rfl⟩ ⟨n, by exact_mod_cast hnS, rfl⟩
      have h2 : (if m ∈ T then m + 1 else 0) = n + 1 := by
        have := congrArg Nat.unpair hcol
        simp [𝓒', hnT] at this
        exact this.2
      by_cases hmT : m ∈ T
      · simp [hmT] at h2; omega
      · simp [hmT] at h2
    have : S = {n} := by
      ext m; simp only [Finset.mem_singleton]
      exact ⟨fun hm => hSeq m hm, fun hm => hm ▸ hnS⟩
    rw [this] at hSsum
    simp at hSsum
    have hn2 := hS2 n hnS
    rw [hSsum] at hn2
    norm_num at hn2
  · rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩
    have hcol : 𝓒' a = 𝓒' b :=
      hSmono ⟨a, haS, rfl⟩ ⟨b, hbS, rfl⟩
    have := congrArg Nat.unpair hcol
    simp [𝓒'] at this
    exact this.1

theorem erdos_46.variants.infinitely_many_disjoint :
    ∀ (𝓒 : ℕ → ℕ), (Set.range 𝓒).Finite →
      ∃ S : ℕ → Finset ℕ, (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        ∀ i, (∀ n ∈ S i, 2 ≤ n) ∧ ∑ n ∈ S i, (1 / n : ℚ) = 1 ∧
          (𝓒 '' (S i : Set ℕ)).Subsingleton := by
  intro 𝓒 h𝓒
  classical
  -- dependent choice on the "used" finset
  have step : ∀ T : Finset ℕ, ∃ U : Finset ℕ, ∃ S : Finset ℕ,
      Disjoint S T ∧ (∀ n ∈ S, 2 ≤ n) ∧ ∑ n ∈ S, (1 / n : ℚ) = 1 ∧
      (𝓒 '' (S : Set ℕ)).Subsingleton ∧ U = T ∪ S := by
    intro T
    obtain ⟨S, h1, h2, h3, h4⟩ := exists_disjoint_from 𝓒 h𝓒 T
    exact ⟨T ∪ S, S, h1, h2, h3, h4, rfl⟩
  choose U S hdisj h2 hsum hmono hU using step
  -- iterate U from ∅
  let T : ℕ → Finset ℕ := fun n => Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ t => U t) n
  have hT0 : T 0 = ∅ := rfl
  have hTsucc : ∀ n, T (n + 1) = U (T n) := fun n => rfl
  refine ⟨fun n => S (T n), ?_, fun n => ⟨h2 (T n), hsum (T n), hmono (T n)⟩⟩
  have hTmono : ∀ {i j}, i ≤ j → T i ⊆ T j := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction k with
    | zero => simp
    | succ k ih =>
      refine Finset.Subset.trans (ih (Nat.le_add_right i k)) ?_
      rw [show i + (k + 1) = (i + k) + 1 by ring, hTsucc, hU]
      exact Finset.subset_union_left
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this j i (Ne.symm hij) (by omega)).symm
  -- S (T i) ⊆ T (i+1) ⊆ T j, and S (T j) disjoint from T j
  rw [Finset.disjoint_left]
  intro n hnSi hnSj
  have hnTj : n ∈ T j := hTmono (show i + 1 ≤ j by omega) (by
    rw [hTsucc, hU]; exact Finset.mem_union_right _ hnSi)
  exact Finset.disjoint_left.mp (hdisj (T j)) hnSj hnTj
theorem erdos_46.variants.positive_rat :
    ∀ (𝓒 : ℕ → ℕ), (Set.range 𝓒).Finite → ∀ q : ℚ, 0 < q →
      ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧ ∑ n ∈ S, (1 / n : ℚ) = q ∧
        (𝓒 '' (S : Set ℕ)).Subsingleton := by
  intro 𝓒 h𝓒 q hq
  classical
  set b := q.den with hb
  set a := q.num.toNat with ha
  have hbpos : 0 < b := q.pos
  have hapos : 0 < a := by
    have : 0 < q.num := by
      rw [← Rat.num_pos] at hq; exact hq
    omega
  have hqeq : q = a / b := by
    have hnum : (a : ℚ) = q.num := by
      rw [ha]
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hq))
    rw [hnum, hb]
    exact (Rat.num_div_den q).symm
  -- disjoint solutions for the scaled colouring n ↦ 𝓒 (b * n)
  obtain ⟨S, hSdisj, hS⟩ := erdos_46.variants.infinitely_many_disjoint
    (fun n => 𝓒 (b * n)) (h𝓒.subset (by rintro _ ⟨n, rfl⟩; exact ⟨b * n, rfl⟩))
  -- T i = b • S i, reciprocal sum 1/b, monochromatic for 𝓒
  let T : ℕ → Finset ℕ := fun i => (S i).image (b * ·)
  have hinj : Function.Injective (b * ·) :=
    fun x y h => Nat.mul_right_cancel hbpos (by simpa [Nat.mul_comm] using h)
  have hTsum : ∀ i, ∑ n ∈ T i, (1 / n : ℚ) = 1 / b := by
    intro i
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    have : ∀ n ∈ S i, (1 / (b * n : ℕ) : ℚ) = (1 / b) * (1 / n) := by
      intro n hn
      have hn2 := (hS i).1 n hn
      push_cast
      rw [one_div, one_div, one_div, ← mul_inv]
      congr 1
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, (hS i).2.1, mul_one]
  have hTmono : ∀ i, (𝓒 '' (T i : Set ℕ)).Subsingleton := by
    intro i
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [T, Finset.coe_image, Set.image_image] at hx hy
    obtain ⟨x', hx'S, rfl⟩ := hx
    obtain ⟨y', hy'S, rfl⟩ := hy
    exact (hS i).2.2 ⟨x', hx'S, rfl⟩ ⟨y', hy'S, rfl⟩
  have hTdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [T, Finset.mem_image] at hn1 hn2
    obtain ⟨x, hx, rfl⟩ := hn1
    obtain ⟨y, hy, hxy⟩ := hn2
    have : x = y := hinj hxy.symm
    subst this
    exact Finset.disjoint_left.mp (hSdisj i j hij) hx hy
  have hT2 : ∀ i, ∀ n ∈ T i, 2 ≤ n := by
    intro i n hn
    simp only [T, Finset.mem_image] at hn
    obtain ⟨x, hx, rfl⟩ := hn
    have hx2 := (hS i).1 x hx
    calc 2 ≤ x := hx2
      _ ≤ b * x := Nat.le_mul_of_pos_left x hbpos
  -- colour of each T i (nonempty since sum = 1/b > 0)
  have hTne : ∀ i, (T i).Nonempty := by
    intro i
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsumi := hTsum i
    rw [h] at hsumi
    simp at hsumi
    have hpos : (0 : ℚ) < 1 / b := by positivity
    rw [← hsumi] at hpos
    simp at hpos
  have hexcol : ∀ i, ∃ c, ∀ m ∈ T i, 𝓒 m = c := by
    intro i
    obtain ⟨n, hn⟩ := hTne i
    exact ⟨𝓒 n, fun m hm => hTmono i ⟨m, by exact_mod_cast hm, rfl⟩ ⟨n, by exact_mod_cast hn, rfl⟩⟩
  choose col hcol using hexcol
  -- pigeonhole: some colour occurs infinitely often
  have hcolrange : (Set.range col).Finite :=
    h𝓒.subset (by rintro _ ⟨i, rfl⟩; obtain ⟨n, hn⟩ := hTne i; exact ⟨n, hcol i n hn⟩)
  obtain ⟨c, hcinf⟩ : ∃ c, {i | col i = c}.Infinite := by
    by_contra h
    push_neg at h
    have : (Set.univ : Set ℕ).Finite := by
      have h1 : (Set.univ : Set ℕ) = ⋃ c ∈ Set.range col, {i | col i = c} := by
        ext i; simp
      rw [h1]
      exact hcolrange.biUnion (fun c _ => h c)
    exact Set.infinite_univ this
  -- pick a indices of colour c
  obtain ⟨I, hIsub, hIcard⟩ := hcinf.exists_subset_card_eq a
  -- union over I
  refine ⟨I.biUnion T, ?_, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_biUnion] at hn
    obtain ⟨i, _, hn⟩ := hn
    exact hT2 i n hn
  · rw [Finset.sum_biUnion (fun i _ j _ hij => hTdisj i j hij)]
    rw [Finset.sum_congr rfl (fun i _ => hTsum i)]
    rw [Finset.sum_const, hIcard, nsmul_eq_mul, hqeq, mul_one_div]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [Finset.coe_biUnion, Set.biUnion_image] at hx hy
    obtain ⟨i, hiI, hxT⟩ := hx
    obtain ⟨j, hjI, hyT⟩ := hy
    have hxi : 𝓒 x = col i := hcol i x (by exact_mod_cast hxT)
    have hyj : 𝓒 y = col j := hcol j y (by exact_mod_cast hyT)
    rw [hxi, hyj, hIsub (by exact_mod_cast hiI), hIsub (by exact_mod_cast hjI)]
end Erdos46

#print axioms Erdos46.erdos_46
#print axioms Erdos46.erdos_46.variants.infinitely_many_disjoint
#print axioms Erdos46.erdos_46.variants.positive_rat
