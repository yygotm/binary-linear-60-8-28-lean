import CodeArithmetic.MacWilliams

namespace Binary60
open BinaryBasics CodeArithmetic Polynomial
open scoped BigOperators Classical Polynomial

-- Single-block polynomial calculation adapted from CodeArithmetic.MacWilliams.
private theorem coeff_minus (w s : ℕ) :
    ((1-X : ℤ[X])^w).coeff s = (-1:ℤ)^s * w.choose s := by
  induction w generalizing s with
  | zero => cases s <;> simp [coeff_one]
  | succ w ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases s with
    | zero => simp [ih]
    | succ s =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

private theorem coeff_kraw (n w j : ℕ) :
    (((1-X : ℤ[X])^w) * (1+X)^(n-w)).coeff j = kraw n w j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_minus, coeff_one_add_X_pow, kraw]

private theorem character_product {n : ℕ} (a : Word n) :
    ∏ i, sign (a i) = sign (∑ i, a i) := by
  suffices ∀ t : Finset (Fin n), ∏ i ∈ t, sign (a i) = sign (∑ i ∈ t, a i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [sign]
  | insert i t hi ih => simp [hi, ih, sign_add]

private noncomputable def entry (a b : F) : ℤ[X] := Polynomial.C (sign (a*b)) * X^b.val

private theorem column_sum (a : F) : ∑ b : F, entry a b = if a = 0 then 1+X else 1-X := by
  have hu : (Finset.univ : Finset F) = {0,1} := by decide
  have tab : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rw [hu]
  have hv : (1 : F).val = 1 := rfl
  rcases tab a with rfl | rfl <;> simp [entry, sign, hv, sub_eq_add_neg]

private theorem enumerator {n : ℕ} (x : Word n) :
    ∑ y : Word n, Polynomial.C (sign (dot x y)) * X^(hammingNorm y) =
      (1-X : ℤ[X])^(hammingNorm x) * (1+X)^(n-hammingNorm x) := by
  classical
  have prod (y : Word n) : ∏ i, entry (x i) (y i) =
      Polynomial.C (sign (dot x y)) * X^(hammingNorm y) := by
    simp only [entry, Finset.prod_mul_distrib, ← map_prod, character_product, dot,
      Finset.prod_pow_eq_pow_sum, norm_eq_sum]
  rw [← Finset.sum_congr rfl (fun y _ => prod y), ← Fintype.prod_sum]
  simp only [column_sum]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => x i ≠ 0)]
  have supp : (Finset.univ.filter fun i => x i ≠ 0).card = hammingNorm x := rfl
  have comp : (Finset.univ.filter fun i => ¬x i ≠ 0).card = n - hammingNorm x := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [supp]
  congr 1
  · trans ∏ _i ∈ Finset.univ.filter (fun i => x i ≠ 0), (1-X : ℤ[X])
    · apply Finset.prod_congr rfl; intro i hi; rw [if_neg (Finset.mem_filter.mp hi).2]
    · simp [supp]
  · trans ∏ _i ∈ Finset.univ.filter (fun i => ¬x i ≠ 0), (1+X : ℤ[X])
    · apply Finset.prod_congr rfl; intro i hi; rw [if_pos (not_not.mp (Finset.mem_filter.mp hi).2)]
    · simp only [Finset.prod_const, comp]


theorem kraw_character {n : ℕ} (x : Word n) (j : ℕ) :
    kraw n (hammingNorm x) j =
      ∑ y : Word n, if hammingNorm y = j then sign (dot x y) else 0 := by
  rw [← coeff_kraw, ← enumerator]
  simp [finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, eq_comm]

private theorem sign_sum {ι : Type*} [Fintype ι] (u : ι → F) :
    (∏ i, sign (u i)) = sign (∑ i, u i) := by
  suffices ∀ s : Finset ι, (∏ i ∈ s,sign (u i))=sign (∑ i ∈ s,u i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | insert i s hi ih => simp [hi,ih,sign_add]

/-- Sum of the block inner products against y, as a functional on the message space. -/
def blockChar {V ι : Type*} [AddCommGroup V] [Module F V] [Fintype ι] {n : ι → ℕ}
    (maps : ∀ i, V →ₗ[F] Word (n i)) (y : ∀ i, Word (n i)) : V →+ F :=
  ∑ i, (dotHom (y i)).comp (maps i).toAddMonoidHom

noncomputable def blockDualCount {V ι : Type*} [AddCommGroup V] [Module F V] [Fintype ι]
    {n : ι → ℕ} (maps : ∀ i, V →ₗ[F] Word (n i)) (j : ι → ℕ) : ℕ :=
  (Finset.univ.filter (fun y : ∀ i, Word (n i) =>
    (∀ i, hammingNorm (y i) = j i) ∧ blockChar maps y=0)).card

/-- Partition MacWilliams in ungrouped form. The maps may have a common kernel. -/
theorem blocks_macWilliams {V ι : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype ι]
    {n : ι → ℕ} (maps : ∀ i, V →ₗ[F] Word (n i)) (j : ι → ℕ) :
    (∑ x : V, ∏ i, kraw (n i) (hammingNorm (maps i x)) (j i)) =
      (Fintype.card V:ℤ)*blockDualCount maps j := by
  classical
  let OK (y : ∀ i, Word (n i)) := ∀ i, hammingNorm (y i)=j i
  have point (x : V) (y : ∀ i, Word (n i)) :
      (∏ i, if hammingNorm (y i)=j i then sign (dot (maps i x) (y i)) else 0) =
      if OK y then sign (blockChar maps y x) else 0 := by
    by_cases h : OK y
    · rw [if_pos h]; simp_rw [if_pos (h _)]
      rw [sign_sum]
      simp [blockChar,dotHom,AddMonoidHom.finset_sum_apply]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [kraw_character,Fintype.prod_sum,point]
  rw [Finset.sum_comm]
  have row (y : ∀ i, Word (n i)) :
      (∑ x : V, if OK y then sign (blockChar maps y x) else 0) =
        if OK y ∧ blockChar maps y=0 then (Fintype.card V:ℤ) else 0 := by
    by_cases h : OK y <;> simp [h,char_sum]
  simp_rw [row]
  unfold blockDualCount
  rw [Finset.card_filter]
  simp only [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change (if OK y ∧ blockChar maps y=0 then _ else _) = _ * ((if OK y ∧ blockChar maps y=0 then 1 else 0 : ℕ):ℤ)
  split_ifs <;> simp
end Binary60
