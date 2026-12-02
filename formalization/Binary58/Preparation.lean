import Binary58.Statement
import Binary58.Spectrum
import Binary58.Transforms

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private theorem weights29 {C : BinaryCode 29} (hk : rank C = 6)
    (hd : HasMinDistanceAtLeast C 14) (even : ∀ x : C, 2 ∣ wt x.val) (x : C) :
    wt x.val ∈ ({0,14,16,20,28} : Finset ℕ) := by
  by_cases hx : x=0
  · simp [hx,wt]
  have lo := hd _ x.property (fun he => hx (Subtype.ext he))
  have hi := weight_le_effective x |>.trans (effective_le C)
  have he := even x
  have hr (h : wt x.val < 28) := residual_bound (k:=5) hk hd x hx h |>.trans (effective_le C)
  have check : ∀ i : Fin 30, 14 ≤ i.val → 2 ∣ i.val →
      (i.val < 28 → g 5 (14-i.val/2)+i.val ≤ 29) →
      i.val ∈ ({0,14,16,20,28} : Finset ℕ) := by decide
  exact check ⟨wt x.val, Nat.lt_succ_of_le hi⟩ lo he hr

private theorem no_even29 {C : BinaryCode 29} (hk : rank C = 6)
    (hd : HasMinDistanceAtLeast C 14) (even : ∀ x : C, 2 ∣ wt x.val) : False := by
  have hg := griesmer C 14 hd
  change g (rank C) 14 ≤ _ at hg
  rw [hk] at hg
  have hfull := full_of_effective (C:=C) (show effective C = 29 by
    have := effective_le C; norm_num [g] at hg; omega)
  have hpair := pairs_zero (unequal_columns (k:=5) hk hd (by decide))
  let ws : Finset ℕ := {0,14,16,20,28}
  have hs := weights29 hk hd even
  have h0 := count_total C ws hs
  have h1 := first_moment hfull
  have h2 := second_moment hfull
  rw [sum_on_weights C ws hs (fun w => (w:ℤ))] at h1
  rw [sum_on_weights C ws hs (fun w => (w:ℤ)^2)] at h2
  change Module.finrank F C = 6 at hk
  have tab (f : ℕ → ℤ) : ∑ w ∈ ws, f w = f 0 + f 14 + f 16 + f 20 + f 28 := by
    simp [ws, add_assoc]
  rw [tab,show rank C=6 from hk] at h0
  rw [tab,hk] at h1
  rw [tab,hk,hpair] at h2
  simp only [count_zero] at h0
  norm_num1 at h0 h1 h2
  obtain ⟨u,hu⟩ := count_pos.mp (show 0 < wordCount C 28 by omega)
  obtain ⟨v,hv⟩ := count_pos.mp (show 0 < wordCount C 20 by omega)
  have hn : v.val+u.val ≠ 0 := by
    intro hh
    have hneg : v.val = -u.val := eq_neg_of_add_eq_zero_left hh
    have bit : ∀ a : F, -a=a := by decide
    have same : -u.val=u.val := funext (fun i => bit _)
    rw [same] at hneg
    rw [hneg] at hv
    omega
  have hlow := hd _ (C.add_mem v.property u.property) hn
  have hpr := projected_pair u v
  have hlen := effective_residual u
  have hwt := weight_le_effective (⟨puncture u.val C v,v,rfl⟩ : (puncture u.val C).range)
  change hammingNorm (puncture u.val C v) ≤ _ at hwt
  have := effective_le C
  omega

theorem no29 : NoCode 29 6 14 := by
  rintro ⟨C,hk,hd⟩
  obtain ⟨E,he,hm,hev⟩ := make_even (d:=7) C 0 hd (by decide)
  exact no_even29 (he.trans hk) hm hev

theorem no28 : NoCode 28 6 13 := by
  rintro ⟨C,hk,hd⟩
  let f := (extendParity (n:=28)).comp C.subtype
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrFun h i.succ
  apply no29
  refine ⟨f.range, (LinearMap.finrank_range_of_inj hinj).trans hk, ?_⟩
  rintro _ ⟨x,rfl⟩ hx
  have lo := hd _ x.property (fun hh => hx ((show x=0 from Subtype.ext hh) ▸ map_zero f))
  change 14 ≤ hammingNorm (extendParity x.val)
  rw [extend_weight]
  omega

theorem no_weight30 {n : ℕ} {C : BinaryCode n} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 28) (he : effective C ≤ 58) (x : C) :
    hammingNorm x.val ≠ 30 := by
  intro hw
  have hx : x ≠ 0 := by intro h; simp [h] at hw
  let R := (puncture x.val C).range
  have hdim := residual_dimension hd x hx (by omega)
  have hdist := residual_distance hd x
  have hlen := effective_residual x
  have hr : rank R = 6 := by change Module.finrank F C = 7 at hk; dsimp [rank,R]; omega
  have hm : HasMinDistanceAtLeast R 13 := by simpa [R,hw] using hdist
  have hg := griesmer R 13 hm
  change g (rank R) 13 ≤ _ at hg
  rw [hr] at hg
  have heq : effective R = 28 := by change effective R + _ ≤ _ at hlen; norm_num [g] at hg; omega
  let E := (compressMap R).range
  have h1 : rank E = 6 := (LinearMap.finrank_range_of_inj (compress_injective R)).trans hr
  have h2 := compress_distance hm
  have hex : ∃ D : BinaryCode (effective R), rank D = 6 ∧ HasMinDistanceAtLeast D 13 := ⟨E,h1,h2⟩
  rw [heq] at hex
  exact no28 hex
end Binary58
