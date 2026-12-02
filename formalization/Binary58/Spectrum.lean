import Binary58.Geometry

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem weight_le_effective {n : ℕ} {C : BinaryCode n} (x : C) :
    hammingNorm x.val ≤ effective C := by
  classical
  unfold hammingNorm effective
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : x.val j = 0
  · simp [h]
  · simp [h, show ∃ y : C, y.val j ≠ 0 from ⟨x,h⟩]

theorem full_of_effective {n : ℕ} {C : BinaryCode n} (h : effective C = n) : full C := by
  intro i hi
  have he := effective_away (C:=C) {i} (by
    intro x j hj
    have hij : j=i := by simpa using hj
    subst j
    exact DFunLike.congr_fun hi x)
  simp only [Finset.card_singleton] at he
  omega

theorem unequal_columns {n k d : ℕ} {C : BinaryCode n} (hk : rank C = k+1)
    (hd : HasMinDistanceAtLeast C d) (hg : n < g k d + 2) :
    ∀ i j : Fin n, i ≠ j → column C i ≠ column C j := by
  intro i j hne he
  have h := shorten_bound hk hd {i} {i,j} (by
    intro x z hz
    obtain ⟨hx,hs⟩ := mem_shorten.mp x.property
    have hi := hs i (Finset.mem_singleton_self i)
    have eq : x.val i = x.val j := DFunLike.congr_fun he (⟨x.val,hx⟩ : C)
    rcases Finset.mem_insert.mp hz with rfl | hj
    · exact hi
    · simpa only [Finset.mem_singleton.mp hj] using eq.symm.trans hi)
  simp [hne] at h
  omega

theorem pairs_zero {n : ℕ} {C : BinaryCode n}
    (hu : ∀ i j : Fin n, i ≠ j → column C i ≠ column C j) : bPairs C = 0 := by
  unfold bPairs
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  exact if_neg (fun h => hu i j (ne_of_lt h.1) h.2)

theorem count_zero {n : ℕ} (C : BinaryCode n) : wordCount C 0 = 1 := by
  classical
  have he : (Finset.univ.filter fun x : C => hammingNorm x.val = 0) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  unfold wordCount
  rw [he, Finset.card_singleton]

theorem count_pos {n : ℕ} {C : BinaryCode n} {w : ℕ} :
    0 < wordCount C w ↔ ∃ x : C, hammingNorm x.val = w := by
  classical
  simp [wordCount, Finset.card_pos, Finset.Nonempty]

theorem sum_on_weights {n : ℕ} (C : BinaryCode n) (s : Finset ℕ)
    (hs : ∀ x : C, hammingNorm x.val ∈ s) (f : ℕ → ℤ) :
    ∑ x : C, f (hammingNorm x.val) = ∑ i ∈ s, f i * wordCount C i := by
  classical
  simp only [wordCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [hs x]

theorem count_total {n : ℕ} (C : BinaryCode n) (s : Finset ℕ)
    (hs : ∀ x : C, hammingNorm x.val ∈ s) :
    ∑ i ∈ s, (wordCount C i : ℤ) = (2:ℤ)^(rank C) := by
  have h := sum_on_weights C s hs (fun _ => 1)
  simpa [rank, Module.card_eq_pow_finrank (K:=F) (V:=C)] using h.symm

theorem mac_on_weights {n : ℕ} (C : BinaryCode n) (s : Finset ℕ)
    (hs : ∀ x : C, hammingNorm x.val ∈ s) (j : ℕ) :
    ∑ i ∈ s, kraw n i j * wordCount C i = (2:ℤ)^(rank C)*wordCount (dual C) j := by
  rw [← sum_on_weights C s hs]
  exact macWilliams C j

end Binary58
