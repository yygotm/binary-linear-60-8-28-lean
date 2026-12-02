import Binary60.D14Spectrum

namespace Binary60.Distance14
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private theorem left_double {n : ℕ} (x y : Word n) : x+(x+y)=y := by
  funext i
  exact (show ∀ a b : F, a+(a+b)=b by decide) _ _

-- If x+y has weight 14, x projects to a word of weight 13 in its residual.
-- A further residual of dimension five would have at most four active sites.
private theorem no_sum14 {C : BinaryCode 31} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 14)
    {x y : C} (hx : wt x.val=20) (hy : wt y.val=20) : wt (x.val+y.val) ≠ 14 := by
  intro hw
  let c := x+y
  have wc : wt c.val=14 := hw
  let R := (puncture c.val C).range
  have hp := projected_pair c x
  change wt x.val + wt (x.val+(x.val+y.val)) = wt c.val + 2*wt (puncture c.val C x) at hp
  rw [left_double] at hp
  let z : R := ⟨_,x,rfl⟩
  have wz : wt z.val=13 := by change wt (puncture c.val C x)=13; omega
  have nz : z≠0 := by rintro h; simp [h,wt] at wz
  have nc : c≠0 := by rintro h; simp [h,wt] at wc
  have dim := residual_dimension hd c nc (by change wt c.val < _; omega)
  have rk : rank R=6 := by change Module.finrank F C=7 at hk; unfold rank; dsimp [R]; omega
  have ds : HasMinDistanceAtLeast R 7 := by
    have h := residual_distance hd c
    change HasMinDistanceAtLeast R (14-wt c.val/2) at h
    simpa only [wc] using h
  have small := effective_residual c
  change effective R + wt c.val ≤ effective C at small
  have bound := effective_le C
  have step := residual_bound (k:=5) rk ds z nz (by omega)
  rw [wz] at step
  norm_num [g] at step
  omega

theorem pair_options {C : BinaryCode 31} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 14)
    (even : ∀ x : C, 2 ∣ wt x.val) {x y : C} (hx : wt x.val=20) (hy : wt y.val=20)
    (hne : x≠y) : wt (x.val+y.val)=16 ∨ wt (x.val+y.val)=20 := by
  have hs := allowed hk hd even (x+y)
  change wt (x.val+y.val) ∈ _ at hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  have := sum_three x.val y.val
  have := distance_add hd hne
  have := no_sum14 hk hd hx hy
  omega

set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
theorem all_intersections12 {C : BinaryCode 31} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 14)
    (even : ∀ x : C, 2 ∣ wt x.val) (many : 3 < wordCount C 20)
    {x y : C} (hx : wt x.val=20) (hy : wt y.val=20) (hne : x≠y) :
    wt (x.val+y.val)=16 := by
  rcases pair_options hk hd even hx hy hne with done|bad
  · exact done
  let S := Finset.univ.filter fun u : C => wt u.val=20
  have ex : ∃ z ∈ S, z ∉ ({x,y,x+y} : Finset C) := by
    by_contra! sub
    have le := Finset.card_le_card sub
    have bnd : ({x,y,x+y} : Finset C).card ≤ 3 := by
      have a := Finset.card_insert_le x ({y,x+y} : Finset C)
      have b := Finset.card_insert_le y ({x+y} : Finset C)
      simp only [Finset.card_singleton] at b
      omega
    change 3 < S.card at many
    omega
  obtain ⟨z,hz,hn⟩ := ex
  simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hz
  have wz := hz
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  have a := pair_options hk hd even hx wz (Ne.symm hn.1)
  have b := pair_options hk hd even hy wz (Ne.symm hn.2.1)
  have c := pair_options hk hd even (x:=x+y) bad wz (Ne.symm hn.2.2)
  change wt (x.val+y.val+z.val)=16 ∨ wt (x.val+y.val+z.val)=20 at c
  have := sum_seven x.val y.val z.val
  omega

end Binary60.Distance14
