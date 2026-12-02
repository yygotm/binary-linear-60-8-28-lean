import CodeArithmetic.Walsh
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Polynomial.Coeff

open scoped BigOperators Classical Polynomial
namespace CodeArithmetic
open BinaryBasics Polynomial

def kraw (n w j : ℕ) : ℤ :=
  ∑ s ∈ Finset.range (j+1), (-1:ℤ)^s * w.choose s * (n-w).choose (j-s)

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

def dual {n : ℕ} (C : BinaryCode n) : BinaryCode n where
  carrier := {y | ∀ x : C, dot x.val y = 0}
  zero_mem' := by simp [dot]
  add_mem' := by intro x y hx hy z; rw [dot_add_right, hx, hy, add_zero]
  smul_mem' := by
    intro r x hx z
    have tab : ∀ r : F, r = 0 ∨ r = 1 := by decide
    rcases tab r with rfl | rfl
    · simp [dot]
    · simpa only [one_smul] using hx z

noncomputable def wordCount {n : ℕ} (C : BinaryCode n) (w : ℕ) : ℕ :=
  (Finset.univ.filter fun x : C => hammingNorm x.val = w).card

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

/-- Grouping the characters by their exponent recovers the paper's dual weight count. -/
theorem macWilliams {n : ℕ} (C : BinaryCode n) (j : ℕ) :
    ∑ x : C, kraw n (hammingNorm x.val) j =
      (2:ℤ)^(Module.finrank F C) * wordCount (dual C) j := by
  classical
  have point (x : C) : kraw n (hammingNorm x.val) j =
      ∑ y : Word n, if hammingNorm y = j then sign (dot x.val y) else 0 := by
    rw [← coeff_kraw, ← enumerator]
    simp [finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, eq_comm]
  simp_rw [point]
  rw [Finset.sum_comm]
  have ct : (Fintype.card C : ℤ) = (2:ℤ)^(Module.finrank F C) := by
    rw [Module.card_eq_pow_finrank (K := F)]; simp
  have term (y : Word n) :
      (∑ x : C, if hammingNorm y = j then sign (dot x.val y) else 0) =
      if hammingNorm y = j ∧ y ∈ dual C then (Fintype.card C : ℤ) else 0 := by
    by_cases hw : hammingNorm y = j
    · simp only [hw, ite_true, true_and]
      let l : C →+ F := (dotHom y).comp C.subtype.toAddMonoidHom
      have eq : l = 0 ↔ y ∈ dual C := by
        constructor
        · exact fun h x => DFunLike.congr_fun h x
        · exact fun h => AddMonoidHom.ext fun x => h x
      have h := char_sum l; rw [if_congr eq rfl rfl] at h
      exact h
    · simp [hw]
  simp_rw [term]
  rw [← ct, wordCount, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_subtype (Finset.univ.filter fun y : Word n => y ∈ dual C)
        (fun y => by simp : ∀ y : Word n, y ∈ Finset.univ.filter (fun z => z ∈ dual C) ↔ y ∈ dual C)
        (fun y : Word n => if hammingNorm y = j then (Fintype.card C : ℤ) else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro y _
  by_cases hw : hammingNorm y = j <;> by_cases hd : y ∈ dual C <;> simp [hw,hd]

end CodeArithmetic
