import CodeArithmetic.Moments
import CodeArithmetic.Griesmer

open scoped BigOperators Classical
namespace CodeArithmetic
open BinaryBasics

def ceilPower (d i : ℕ) : ℕ := if d=0 then 0 else (d-1)/2^i+1

theorem ceilPower_half (d i : ℕ) : ceilPower ((d+1)/2) i = ceilPower d (i+1) := by
  cases d with
  | zero => simp [ceilPower]
  | succ d =>
    have hh : (d+1+1)/2 = d/2+1 := by omega
    simp only [hh, ceilPower, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 2]

theorem g_sum (k d : ℕ) : g k d = ∑ i ∈ Finset.range k, ceilPower d i := by
  induction k generalizing d with
  | zero => simp [g]
  | succ k ih =>
    rw [g, ih, Finset.sum_range_succ']
    simp_rw [ceilPower_half]
    have hh : ceilPower d 0 = d := by cases d <;> simp [ceilPower]
    rw [hh, Nat.add_comm]

theorem griesmer_bound {n : ℕ} (C : BinaryCode n) (d : ℕ) (h : HasMinDistanceAtLeast C d) :
    ∑ i ∈ Finset.range (Module.finrank F C), ceilPower d i ≤ n := by
  rw [← g_sum]; exact (griesmer C d h).trans (effective_le C)

theorem by_weight {n : ℕ} (C : BinaryCode n) (f : ℕ → ℤ) :
    ∑ w ∈ Finset.range (n+1), f w * (wordCount C w : ℤ) = ∑ x : C, f (hammingNorm x.val) := by
  classical
  simp only [wordCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  have le : hammingNorm x.val ≤ n := by
    change (Finset.univ.filter _).card ≤ n
    simpa using (Finset.card_le_card (Finset.filter_subset (fun i => x.val i ≠ 0) Finset.univ))
  simp [Finset.mem_range, show hammingNorm x.val < n+1 by omega]

theorem moments012 {n : ℕ} {C : BinaryCode n} (h : full C) :
    (∑ w ∈ Finset.range (n+1), (wordCount C w : ℤ)) = (2:ℤ)^(Module.finrank F C) ∧
    2 * (∑ w ∈ Finset.range (n+1), (w:ℤ)*wordCount C w) = (2:ℤ)^(Module.finrank F C)*n ∧
    4 * (∑ w ∈ Finset.range (n+1), (w:ℤ)^2*wordCount C w) =
      (2:ℤ)^(Module.finrank F C)*((n:ℤ)^2+n+2*bPairs C) := by
  constructor
  · have he := by_weight C (fun _ => 1)
    simpa [Module.card_eq_pow_finrank (K := F) (V := C)] using he
  · constructor
    · rw [by_weight C (fun w => (w:ℤ))]; exact first_moment h
    · rw [by_weight C (fun w => (w:ℤ)^2)]; exact second_moment h

theorem macWilliams_counts {n : ℕ} (C : BinaryCode n) (j : ℕ) :
    ∑ w ∈ Finset.range (n+1), kraw n w j * wordCount C w =
    (2:ℤ)^(Module.finrank F C)*wordCount (dual C) j := by
  rw [by_weight C (fun w => kraw n w j)]; exact macWilliams C j

end CodeArithmetic
