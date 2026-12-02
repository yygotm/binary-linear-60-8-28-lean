import Binary58.Preparation
import CodeArithmetic.Cubic

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private theorem three_bit (x a b c : F) :
    let v := fun u : F => (u.val : ℤ)
    diff c (diff b (diff a v)) x =
      4 * sign x * a.val * b.val * c.val := by
  revert x a b c
  decide

theorem halfWeight_degree {n : ℕ} (C : BinaryCode n) (h : ∀ x : C, 2 ∣ hammingNorm x.val) :
    degreeLE 2 (fun x : C => ((hammingNorm x.val / 2 : ℕ) : F)) := by
  intro a b c x
  let W := fun x : C => (hammingNorm x.val : ℤ)
  let Q := fun x : C => ((hammingNorm x.val / 2 : ℕ) : ℤ)
  let T := fun x : C => ∑ i, ((x.val i).val : ℤ)
  have eW : W = T := by funext y; simp [W,T,norm_eq_sum]
  have three : diff c (diff b (diff a T)) x =
      4 * ∑ i, sign (x.val i) * (a.val i).val * (b.val i).val * (c.val i).val := by
    simp only [T,diff, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hv := three_bit (x.val i) (a.val i) (b.val i) (c.val i)
    simpa only [diff, Submodule.coe_add, Pi.add_apply, mul_assoc] using hv
  have fact : W = fun y => 2 * Q y := by
    funext y
    have hn := Nat.mul_div_cancel' (h y)
    change (hammingNorm y.val : ℤ) = 2 * ((hammingNorm y.val / 2 : ℕ) : ℤ)
    exact_mod_cast hn.symm
  rw [← eW, fact] at three
  have calcQ : diff c (diff b (diff a Q)) x =
      2 * ∑ i, sign (x.val i) * (a.val i).val * (b.val i).val * (c.val i).val := by
    simp only [diff, ← mul_sub] at three ⊢
    omega
  change diff c (diff b (diff a (fun y : C => ((hammingNorm y.val / 2 : ℕ) : F)))) x = 0
  have hz := congrArg (fun z : ℤ => (z:F)) calcQ
  simpa only [diff,Q,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_neg,
    Int.cast_ofNat, show (2:F) = 0 by decide, neg_zero, zero_mul] using hz


-- The quadratic mass lower bound applies directly on the subtype C.
theorem four_divisible {n : ℕ} {C : BinaryCode n} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 28) (he : n ≤ 58) (hf : full C)
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) (x : C) : 4 ∣ hammingNorm x.val := by
  let q := fun y : C => ((hammingNorm y.val / 2 : ℕ) : F)
  have hc : Fintype.card C = 128 := by rw [Module.card_eq_pow_finrank (K:=F), show Module.finrank F C=7 from hk]; decide
  by_contra h
  have hn : q x ≠ 0 := by
    intro hz
    have hz' := congrArg ZMod.val hz
    change (((hammingNorm x.val / 2 : ℕ) : ZMod 2)).val = (0 : ZMod 2).val at hz'
    rw [ZMod.val_natCast, ZMod.val_zero] at hz'
    have hv := ev x
    omega
  have hm := minimum_mass 2 q (halfWeight_degree C ev) ⟨x,hn⟩
  rw [hc] at hm
  have hp (y : C) :
      6 * ((q y).val : ℤ) + (if y = 0 then 0 else 28) ≤ (hammingNorm y.val : ℤ) := by
    by_cases hy : y=0
    · simp [hy,q]
    · rw [if_neg hy]
      have low := hd _ y.property (fun e => hy (Subtype.ext e))
      have thirty := no_weight30 hk hd ((effective_le C).trans he) y
      have hy2 := ev y
      simp only [q, ZMod.val_natCast]
      omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hp y)
  have constant : (∑ y : C, (if y=0 then (0:ℤ) else 28)) = 127 * 28 := by
    have hset : (Finset.univ.filter fun y : C => ¬ y=0) = Finset.univ.erase 0 := by ext; simp
    simp [Finset.sum_ite, hset, Finset.card_erase_of_mem, hc]
  have first := first_moment hf
  rw [show Module.finrank F C = 7 from hk] at first
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, constant] at sum
  have mq : (mass q : ℤ) = ∑ y : C, ((q y).val : ℤ) := by simp [mass]
  rw [← mq] at sum
  norm_num at first hm sum
  omega

end Binary58
