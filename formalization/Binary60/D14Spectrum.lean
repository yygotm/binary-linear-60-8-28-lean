import Binary60.D14Reduction

namespace Binary60.Distance14
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

-- At a fixed coordinate a nonzero linear form on two (three) bits takes
-- the value one twice (four times). Summing bounds the weights of its sums.
theorem sum_three {n : ℕ} (x y : Word n) :
    wt x + wt y + wt (x+y) ≤ 2*n := by
  simp only [wt,norm_eq_sum,← Finset.sum_add_distrib,Pi.add_apply]
  have bit : ∀ a b : F, a.val+b.val+(a+b).val ≤ 2 := by decide
  simpa [Nat.mul_comm] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin n) _ => bit (x j) (y j)))

theorem sum_seven {n : ℕ} (x y z : Word n) :
    wt x + wt y + wt z + wt (x+y) + wt (x+z) + wt (y+z) + wt (x+y+z) ≤ 4*n := by
  simp only [wt,norm_eq_sum,← Finset.sum_add_distrib,Pi.add_apply]
  have bit : ∀ a b c : F, a.val+b.val+c.val+(a+b).val+(a+c).val+(b+c).val+(a+b+c).val ≤ 4 := by decide
  simpa [Nat.mul_comm] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin n) _ => bit (x j) (y j) (z j)))

theorem distance_add {n d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    {x y : C} (hne : x≠y) : d ≤ wt (x.val+y.val) :=
  hd _ (C.add_mem x.property y.property)
    (fun he => hne (Subtype.ext ((CodeArithmetic.add_eq_zero_iff_eq _ _).mp he)))

set_option linter.constructorNameAsVariable false in
theorem high_unique {C : BinaryCode 31} (hd : HasMinDistanceAtLeast C 14)
    (w : ℕ) (hw : 24<w) : wordCount C w ≤ 1 := by
  unfold wordCount
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  change wt x.val=w at hx
  change wt y.val=w at hy
  by_contra ne
  have := distance_add hd ne
  have := sum_three x.val y.val
  omega

set_option linter.constructorNameAsVariable false in
private theorem at_most_two24 {C : BinaryCode 31} (hd : HasMinDistanceAtLeast C 14) :
    wordCount C 24 ≤ 2 := by
  by_contra! many
  unfold wordCount at many
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp many
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  change wt x.val=24 at hx
  change wt y.val=24 at hy
  change wt z.val=24 at hz
  have ab := distance_add hd hxy
  have ac := distance_add hd hxz
  have bc := distance_add hd hyz
  have small := sum_three x.val y.val
  have nz : x+y≠z := by
    intro eq
    have v : wt (x.val+y.val)=wt z.val := congrArg (fun u : C => wt u.val) eq
    omega
  have large := distance_add hd nz
  change 14 ≤ wt (x.val+y.val+z.val) at large
  have := sum_seven x.val y.val z.val
  omega

theorem profile {C : BinaryCode 31} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 14)
    (even : ∀ x : C, 2 ∣ wt x.val) :
    wordCount C 24=0 ∧ wordCount C 30=0 ∧
    ((wordCount C 14=80 ∧ wordCount C 16=19 ∧ wordCount C 20=28 ∧ wordCount C 28=0) ∨
     (wordCount C 14=72 ∧ wordCount C 16=33 ∧ wordCount C 20=21 ∧ wordCount C 28=1)) := by
  let ws : Finset ℕ := {0,14,16,20,24,28,30}
  have hs := allowed hk hd even
  obtain ⟨hf,hin⟩ := projective31 hk hd
  have hp := pairs_zero (C:=C) (fun i j h e => h (hin e))
  have h0 := count_total C ws hs
  have h1 := first_moment hf
  have h2 := second_moment hf
  rw [sum_on_weights C ws hs (fun w => (w:ℤ))] at h1
  rw [sum_on_weights C ws hs (fun w => (w:ℤ)^2)] at h2
  have tab (f : ℕ → ℤ) : ∑ w ∈ ws, f w = f 0 + f 14 + f 16 + f 20 + f 24 + f 28 + f 30 := by
    simp [ws,add_assoc]
  rw [tab,hk] at h0
  change Module.finrank F C=7 at hk
  rw [tab,hk] at h1
  rw [tab,hk,hp] at h2
  simp only [count_zero] at h0
  norm_num1 at h0 h1 h2
  have eqn : 3 * (wordCount C 20 : ℤ) + 10 * wordCount C 24 + 21 * wordCount C 28 +
      28 * wordCount C 30 = 84 := by linarith only [h0,h1,h2]
  have u30 := high_unique hd 30 (by decide)
  have z30 : wordCount C 30 = 0 := by
    by_contra! ne
    obtain ⟨x,hx⟩ := count_pos.mp (show 0<wordCount C 30 by omega)
    change wt x.val=30 at hx
    have exclude (w : ℕ) (lo : 18<w) (hi : w<30) : wordCount C w = 0 := by
      by_contra! pos
      obtain ⟨y,hy⟩ := count_pos.mp (show 0<wordCount C w by omega)
      change wt y.val=w at hy
      have dl := distance_add hd (show x≠y by rintro rfl; omega)
      have := sum_three x.val y.val
      omega
    have := exclude 20 (by decide) (by decide)
    have := exclude 24 (by decide) (by decide)
    have := exclude 28 (by decide) (by decide)
    omega
  have c24 := at_most_two24 hd
  have c28 := high_unique hd 28 (by decide)
  omega

end Binary60.Distance14
