import Binary60.GlobalBounds
import Binary60.Periods
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private def base {X : Type*} [Zero X] [DecidableEq X] (x : X) : ℤ :=
  if x=0 then 0 else 32

private theorem sum_base {X : Type*} [Zero X] [Fintype X] [DecidableEq X] :
    (∑ x:X, base x)=32*((Fintype.card X:ℤ)-1) := by
  have p (x:X) : base x=32-(if x=0 then 32 else 0) := by by_cases h : x=0 <;> simp [base,h]
  simp_rw [p]; rw [Finset.sum_sub_distrib]; simp; ring

private theorem weight_on {C : BinaryCode 60} (h : support60 C) (x : C)
    (hx : cubic x.val=1) (hn : x≠0) : 32≤hammingNorm x.val := by
  have w := h x
  have z : hammingNorm x.val≠0 := fun h => hn (Subtype.ext (hammingNorm_eq_zero.mp h))
  simp only [Finset.mem_insert,Finset.mem_singleton] at w
  rcases w with w|w|w|w|w|w
  · exact (z w).elim
  · unfold cubic at hx; rw [w] at hx
    exact ((by decide : (1:F)+((28/4:ℕ):F)≠1) hx).elim
  all_goals omega

private theorem mean_image {s} {C : BinaryCode 60} (f : Word s →ₗ[F] C) (inj : Function.Injective f) :
    2*(∑ u:Word s,(hammingNorm (f u).val:ℤ))=2^s*(effective (C.subtype.comp f).range:ℤ) := by
  let g := C.subtype.comp f
  letI : Fintype g.range := Subtype.fintype _
  let e := LinearEquiv.ofInjective g (C.subtype_injective.comp inj)
  have sum := e.toEquiv.sum_comp (fun y:g.range => (hammingNorm y.val:ℤ))
  have card : (Fintype.card g.range:ℤ)=2^s := by
    rw [←Fintype.card_congr e.toEquiv]; simp [Word,Fintype.card_fun]
  have eq := mean_weight g.range
  calc
    _ = 2*(∑ x:g.range,(hammingNorm x.val:ℤ)) := congrArg (2*·) sum
    _ = _ := eq.trans (congrArg (·*(effective g.range:ℤ)) card)

private theorem nonzero_support {s} {C : BinaryCode 60} (hs : support60 C)
    (f : Word s →ₗ[F] C) (inj : Function.Injective f)
    (period : ∀ x u, cubic (x+f u).val=cubic x.val) :
    ∀ u, base u≤(hammingNorm (f u).val:ℤ) := by
  intro u
  by_cases h : u=0
  · simp [h,base]
  have q := period 0 u
  simp only [zero_add] at q
  have v := weight_on hs (f u) (q.trans (by simp [cubic])) (fun e => h (inj (e.trans f.map_zero.symm)))
  simpa [base,h] using (show (32:ℤ)≤hammingNorm (f u).val by exact_mod_cast v)

theorem no_five_periods {C : BinaryCode 60} (hs : support60 C) :
    ¬HasPeriods (fun x:C => cubic x.val) 5 := by
  rintro ⟨f,inj,period⟩
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => nonzero_support hs f inj period u)
  rw [sum_base] at h
  have m := mean_image f inj
  have l := effective_le (C.subtype.comp f).range
  norm_num [Word,Fintype.card_fun] at h
  omega

private theorem mass_count {X : Type*} [Fintype X] (q : X → F) :
    mass q=(Finset.univ.filter (fun x => q x=1)).card := by
  classical
  rw [mass,Finset.card_filter]
  apply Finset.sum_congr rfl; intro x _
  exact (by decide : ∀ t:F, t.val=if t=1 then 1 else 0) _

private theorem support_outside {C : BinaryCode 60} (f : Word 3 →ₗ[F] C)
    (inj : Function.Injective f) (hm : mass (fun x:C => cubic x.val)=48) :
    ∃ y:C, cubic y.val=1 ∧ y∉f.range := by
  classical
  by_contra! hn
  have sub : (Finset.univ.filter (fun y:C => cubic y.val=1)) ⊆
      Finset.univ.image (fun u:Word 3 => f u) := by
    intro x hx
    obtain ⟨u,hu⟩ := hn x (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩
  have le := Finset.card_le_card sub
  rw [←mass_count,hm,Finset.card_image_of_injective _ inj] at le
  norm_num [Word,Fintype.card_fun] at le

theorem no_three_periods_at_48 {C : BinaryCode 60} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    (hm : mass (fun x:C => cubic x.val)=48) : ¬HasPeriods (fun x:C => cubic x.val) 3 := by
  rintro ⟨f,inj,per⟩
  have hs := support_of_four hk hd four
  let g := C.subtype.comp f
  have low := nonzero_support hs f inj per
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => low u)
  rw [sum_base] at s
  norm_num [Word,Fintype.card_fun] at s
  have m := mean_image f inj
  change 2*(∑ u:Word 3,(hammingNorm (f u).val:ℤ))=8*(effective g.range:ℤ) at m
  have ell : 56≤effective g.range := by omega
  have cos (y:C) (hy : cubic y.val=1) (out : y∉f.range) :
      2*(∑ u:Word 3,(hammingNorm (g u+y.val):ℤ))≤8*(120-(effective g.range:ℤ)) ∧
      ∀ u:Word 3, (32:ℤ)≤hammingNorm (g u+y.val) := by
    refine ⟨?_,?_⟩
    · have e := coset_weight g y.val
      have card : Fintype.card (Word 3)=8 := by simp [Word,Fintype.card_fun]
      rw [card] at e
      exact e
    intro u
    have h : y+f u≠0 := by
      intro eq; apply out
      have e : y=f u := Subtype.ext ((CodeArithmetic.add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val eq))
      exact ⟨u,e.symm⟩
    have hw := weight_on hs _ ((per y u).trans hy) h
    exact_mod_cast (show 32≤hammingNorm (g u+y.val) by simpa [g,add_comm] using hw)
  obtain ⟨y,hy,hout⟩ := support_outside f inj hm
  obtain ⟨c,d⟩ := cos y hy hout
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => d u)
  norm_num [Word,Fintype.card_fun] at total
  have eff : effective g.range=56 := by omega
  have image_exact (u:Word 3) : (hammingNorm (f u).val:ℤ)=base u := by
    apply sub_eq_zero.mp
    apply (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
      (fun v _ => sub_nonneg.mpr (low v))).mp _ u (Finset.mem_univ _)
    rw [Finset.sum_sub_distrib,sum_base]
    norm_num [Word,Fintype.card_fun]; omega
  have no40 : A C 3=0 := by
    by_contra ne
    have nonneg : 0≤A C 3 := by exact_mod_cast Nat.zero_le (wordCount C 40)
    obtain ⟨z,hn,hz⟩ := high_word (i:=3) (C:=C) (by omega)
    have w := weight_eq (four z)
    have hw : hammingNorm z.val=40 := by omega
    have bit : cubic z.val=1 := by unfold cubic; rw [hw]; decide
    by_cases h : z∈f.range
    · obtain ⟨u,rfl⟩ := h
      have hh := image_exact u
      unfold base at hh; split at hh <;> omega
    obtain ⟨c',d'⟩ := cos z bit h
    have ss := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => d' u)
    norm_num [Word,Fintype.card_fun] at ss
    have ex : (∑ u:Word 3,((hammingNorm (g u+z.val):ℤ)-32))=0 := by
      rw [Finset.sum_sub_distrib]; norm_num [Word,Fintype.card_fun]; omega
    have zz := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sub_nonneg.mpr (d' u))).mp ex 0 (Finset.mem_univ _)
    simp [hw] at zz
  have mass := cubic_mass hk hd four
  have b := (distribution hk hd four).2.2.2
  have hi := high_B_bound hk hd four
  omega
end Binary60
