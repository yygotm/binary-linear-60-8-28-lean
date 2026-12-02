import CodeArithmetic.Walsh

open scoped BigOperators Classical
namespace CodeArithmetic
open BinaryBasics

def diff {G H : Type*} [Add G] [Sub H] (a : G) (f : G → H) (x : G) : H := f (x+a) - f x

/-- Finite difference degree for Boolean functions, including the constant functions in degree zero. -/
def degreeLE {G : Type*} [AddGroup G] : ℕ → (G → F) → Prop
  | 0, f => ∀ a x, diff a f x = 0
  | r+1, f => ∀ a, degreeLE r (diff a f)

def mass {G : Type*} [Fintype G] (f : G → F) : ℕ := ∑ x, (f x).val

private theorem wt_diff_le {G : Type*} [AddGroup G] [Fintype G] (a : G) (f : G → F) :
    mass (diff a f) ≤ 2*mass f := by
  have tab : ∀ a b : F, (a-b).val ≤ a.val+b.val := by decide
  calc
    _ ≤ ∑ x, ((f (x+a)).val + (f x).val) := Finset.sum_le_sum fun x _ => tab _ _
    _ = _ := by
      have shift : ∑ x, (f (x+a)).val = ∑ x, (f x).val := Equiv.sum_comp (Equiv.addRight a) (fun u : G => (f u).val)
      rw [Finset.sum_add_distrib,shift]
      simp [mass, two_mul]

private theorem constant_mass {G : Type*} [AddCommGroup G] [Fintype G] {f : G → F}
    (hn : ∃ x, f x ≠ 0) (he : ∀ a x, diff a f x = 0) : mass f = Fintype.card G := by
    obtain ⟨a,ha⟩ := hn
    have tab : ∀ u : F, u ≠ 0 → u.val = 1 := by decide
    have allx (x : G) : (f x).val = 1 := by
      have hh := sub_eq_zero.mp (he (x-a) a)
      rw [show a+(x-a)=x by abel] at hh
      exact tab _ (hh.symm ▸ ha)
    simp [mass,allx]

theorem minimum_mass {G : Type*} [AddCommGroup G] [Fintype G] (r : ℕ) (f : G → F)
    (h : degreeLE r f) (hn : ∃ x, f x ≠ 0) : Fintype.card G ≤ 2^r * mass f := by
  induction r generalizing f with
  | zero => simp [constant_mass hn h]
  | succ r ih =>
    by_cases he : ∀ a x, diff a f x = 0
    · rw [constant_mass hn he]; exact Nat.le_mul_of_pos_left _ (by positivity)
    · push_neg at he
      obtain ⟨a,x,hx⟩ := he
      have lower := ih (diff a f) (h a) ⟨x,hx⟩
      have upper := Nat.mul_le_mul_left (2^r) (wt_diff_le a f)
      rw [pow_succ, Nat.mul_assoc]
      exact lower.trans upper

private theorem four_bit (x a b c d : F) :
    let v := fun u : F => (u.val : ℤ)
    diff d (diff c (diff b (diff a v))) x =
      -8 * sign x * a.val * b.val * c.val * d.val := by
  revert x a b c d
  decide

theorem quarterWeight_degree {n : ℕ} (C : BinaryCode n) (h : ∀ x : C, 4 ∣ hammingNorm x.val) :
    degreeLE 3 (fun x : C => ((hammingNorm x.val / 4 : ℕ) : F)) := by
  intro a b c d x
  let W := fun x : C => (hammingNorm x.val : ℤ)
  let Q := fun x : C => ((hammingNorm x.val / 4 : ℕ) : ℤ)
  let T := fun x : C => ∑ i, ((x.val i).val : ℤ)
  have eW : W = T := by funext y; simp [W,T,norm_eq_sum]
  have four : diff d (diff c (diff b (diff a T))) x =
      -8 * ∑ i, sign (x.val i) * (a.val i).val * (b.val i).val * (c.val i).val * (d.val i).val := by
    simp only [T,diff, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hv := four_bit (x.val i) (a.val i) (b.val i) (c.val i) (d.val i)
    simpa only [diff, Submodule.coe_add, Pi.add_apply, mul_assoc] using hv
  have fact : W = fun y => 4 * Q y := by
    funext y
    have hn := Nat.mul_div_cancel' (h y)
    change (hammingNorm y.val : ℤ) = 4 * ((hammingNorm y.val / 4 : ℕ) : ℤ)
    exact_mod_cast hn.symm
  rw [← eW, fact] at four
  have calcQ : diff d (diff c (diff b (diff a Q))) x =
      -2 * ∑ i, sign (x.val i) * (a.val i).val * (b.val i).val * (c.val i).val * (d.val i).val := by
    simp only [diff, ← mul_sub] at four ⊢
    omega
  change diff d (diff c (diff b (diff a (fun y : C => ((hammingNorm y.val / 4 : ℕ) : F))))) x = 0
  have hz := congrArg (fun z : ℤ => (z:F)) calcQ
  simpa only [diff,Q,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_neg,
    Int.cast_ofNat, show (2:F) = 0 by decide, neg_zero, zero_mul] using hz

theorem quarterWeight_minimum {n : ℕ} (C : BinaryCode n) (h : ∀ x : C, 4 ∣ hammingNorm x.val)
    (hn : ∃ x : C, ((hammingNorm x.val / 4 : ℕ) : F) ≠ 0) :
    Fintype.card C ≤ 8 * mass (fun x : C => ((hammingNorm x.val / 4 : ℕ) : F)) :=
  minimum_mass 3 _ (quarterWeight_degree C h) hn

end CodeArithmetic
