import CodeArithmetic.MacWilliams

open scoped BigOperators Classical
namespace CodeArithmetic
open BinaryBasics

def column {n : ℕ} (C : BinaryCode n) (i : Fin n) : C →+ F where
  toFun x := x.val i
  map_zero' := rfl
  map_add' _ _ := rfl

def full {n : ℕ} (C : BinaryCode n) : Prop := ∀ i, column C i ≠ 0

noncomputable def bPairs {n : ℕ} (C : BinaryCode n) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ column C i = column C j then 1 else 0

private theorem sign_column {n : ℕ} {C : BinaryCode n} (h : full C) (i : Fin n) :
    ∑ x : C, sign (x.val i) = 0 := by
  have he := char_sum (column C i)
  rwa [if_neg (h i)] at he

private theorem sgn_bit : ∀ a : F, 2 * (a.val : ℤ) = 1 - sign a := by decide

private theorem card_code {n : ℕ} (C : BinaryCode n) :
    (Fintype.card C : ℤ) = (2:ℤ)^(Module.finrank F C) := by
  rw [Module.card_eq_pow_finrank (K := F)]; simp

theorem first_moment {n : ℕ} {C : BinaryCode n} (h : full C) :
    2 * ∑ x : C, (hammingNorm x.val : ℤ) = (2:ℤ)^(Module.finrank F C) * n := by
  simp only [norm_eq_sum, Nat.cast_sum, Finset.mul_sum, sgn_bit]
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib, sign_column h, card_code C, mul_comm]

private theorem pair_moment {n : ℕ} {C : BinaryCode n} (h : full C) (i j : Fin n) :
    ∑ x : C, 4 * ((x.val i).val : ℤ) * ((x.val j).val : ℤ) =
    (Fintype.card C : ℤ) * (1 + if column C i = column C j then 1 else 0) := by
  have tab : ∀ a b : F, 4*(a.val : ℤ)*b.val = 1 - sign a - sign b + sign (a+b) := by decide
  have he := char_sum (column C i + column C j)
  have hz : column C i + column C j = 0 ↔ column C i = column C j := by
    have tt : ∀ a b : F, a+b=0 ↔ a=b := by decide
    constructor
    · intro hh; ext x; exact (tt _ _).mp (DFunLike.congr_fun hh x)
    · intro hh; ext x; exact (tt _ _).mpr (DFunLike.congr_fun hh x)
  rw [if_congr hz rfl rfl] at he
  change ∑ x : C, sign (x.val i + x.val j) = _ at he
  simp_rw [tab]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sign_column h, he,
    sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  split_ifs <;> ring

private theorem ordered_eq {n : ℕ} (C : BinaryCode n) :
    (∑ i : Fin n, ∑ j : Fin n, if column C i = column C j then (1:ℤ) else 0) =
    n + 2*bPairs C := by
  let p := fun i j : Fin n => if i < j ∧ column C i = column C j then (1:ℤ) else 0
  have split (i j : Fin n) : (if column C i = column C j then (1:ℤ) else 0) =
      (if i=j then 1 else 0) + p i j + p j i := by
    rcases lt_trichotomy i j with ht|rfl|ht
    · simp [p, ht, ne_of_lt ht, not_lt.mpr (le_of_lt ht)]
    · simp [p]
    · simp [p, ht, ne_of_gt ht, not_lt.mpr (le_of_lt ht), eq_comm]
  simp_rw [split, Finset.sum_add_distrib]
  have sym : (∑ i : Fin n, ∑ j : Fin n, p j i) = ∑ i : Fin n, ∑ j : Fin n, p i j := Finset.sum_comm
  rw [sym]
  simp [bPairs, p, two_mul, add_assoc]

theorem second_moment {n : ℕ} {C : BinaryCode n} (h : full C) :
    4 * ∑ x : C, (hammingNorm x.val : ℤ)^2 =
      (2:ℤ)^(Module.finrank F C) * ((n:ℤ)^2+n+2*bPairs C) := by
  have expand (x : C) : 4*(hammingNorm x.val : ℤ)^2 =
      ∑ i : Fin n, ∑ j : Fin n, 4*((x.val i).val:ℤ)*(x.val j).val := by
    simp only [norm_eq_sum, Nat.cast_sum, pow_two, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  simp_rw [pair_moment h, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [ordered_eq]
  simp [card_code C, pow_two] <;> ring

end CodeArithmetic
