import Binary60.W8Flat

namespace Binary60.Low
open CodeArithmetic BinaryBasics
open scoped BigOperators Classical

theorem even_sum {d : ℕ} {f : Y→F} (hd : degreeLE d f) (lt : d<5) :
    ∑ y, f y=0 := by
  obtain ⟨A,de,eq⟩ := anf_of_degree hd
  simp_rw [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  have div : 2 ∣ mass (mono s) := by
    rw [mono_mass]; exact dvd_pow_self 2 (by have := de s hs; omega)
  have cast := (ZMod.natCast_eq_zero_iff (mass (mono s)) 2).mpr div
  simpa only [mass,Nat.cast_sum,ZMod.natCast_zmod_val] using cast

theorem parity3 {f : Y→F} (h : degreeLE 3 f) : 2 ∣ (supp f).card := by
  rw [card_supp]
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  simpa only [mass,Nat.cast_sum,ZMod.natCast_zmod_val] using even_sum h (by decide)

theorem center3 {f : Y→F} (h : degreeLE 3 f) : total (supp f)=0 := by
  funext i
  have eq := even_sum (mulDeg 3 1 h (coordDeg i)) (by decide)
  change ∑ x, f x*x i = 0 at eq
  simp only [total,supp,Finset.sum_apply,Finset.sum_filter,Pi.zero_apply]
  convert eq using 1
  apply Finset.sum_congr rfl; intro y _
  rcases bitCases (f y) with hy|hy <;> simp [hy]

theorem small3 {f : Y→F} (h : degreeLE 3 f) (ne : (supp f).Nonempty) : 4 ≤ (supp f).card := by
  obtain ⟨y,hy⟩ := ne
  have m := minimum_mass 3 f h ⟨y,mem_supp.mp hy⟩
  rw [← card_supp] at m
  norm_num [Y,Word,Fintype.card_fun,F] at m
  omega

theorem quad5 {q : Y → F} (deg : degreeLE 2 q) (pos : 0<mass q) (lo : mass q<16) :
    ∃ K : Submodule F Y, (mass q=8 ∧ Module.finrank F K=3 ∨ mass q=12 ∧ Module.finrank F K=1) ∧
    ∀ u∈K, ∀ y, q (y+u)=q y := by
  let B := polarMap deg
  let K := B.ker
  let r := Module.finrank F B.range
  have hp := hasPolar_of_degree deg
  have gs := gauss_squared hp
  have sw : (∑ x, sign (q x)) = 32-2*(mass q:ℤ) := by simpa only [mass,Nat.cast_sum,show (2:ℤ)^5=32 by decide] using signed_weight q
  rw [sw] at gs
  have rk := B.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at rk
  change r+Module.finrank F K=5 at rk
  change (32-2*(mass q:ℤ))^2=0 ∨ (32-2*(mass q:ℤ))^2=2^(10-r) at gs
  have tab : ∀ m : Fin 16, ∀ k : Fin 6, 0 < m.val →
      ((32-2*(m.val:ℤ))^2=0 ∨ (32-2*(m.val:ℤ))^2=2^(10-k.val)) →
      (m.val=8 ∧ k.val=2) ∨ (m.val=12 ∧ k.val=4) := by decide
  have choices := tab ⟨_,lo⟩ ⟨r,by omega⟩ pos gs
  change (mass q=8 ∧ r=2) ∨ (mass q=12 ∧ r=4) at choices
  refine ⟨K,?_,?_⟩
  · change (mass q=8 ∧ Module.finrank F K=3) ∨ (mass q=12 ∧ Module.finrank F K=1)
    omega
  intro u hu y
  have step (x : Y) : q (x+u)=q x+(q u+q 0) := by
    rw [hp,show B u=0 from hu]; simp [dot]
  by_cases h : q u+q 0=0
  · simpa only [h,add_zero] using step y
  have t := Equiv.sum_comp (Equiv.addRight u) (fun x => sign (q x))
  change (∑ x, sign (q (x+u)))=∑ x, sign (q x) at t
  have neg (x : Y) : sign (q (x+u))= -sign (q x) := by
    rw [step,sign_add,show sign (q u+q 0)= -1 from if_neg h,mul_neg_one]
  simp_rw [neg] at t; rw [Finset.sum_neg_distrib,sw] at t; omega

theorem quad_flat {q : Y→F} (hd : degreeLE 2 q) (hm : mass q=8) : Flat (supp q) := by
  obtain ⟨K,ch,inv⟩ := quad5 hd (by omega) (by omega)
  have dim : Module.finrank F K=3 := by omega
  have card : Fintype.card K=8 := by rw [Module.card_eq_pow_finrank (K:=F),dim]; decide
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(supp q).card by rw [card_supp,hm]; decide)
  let cos := Finset.univ.image (fun u : K => a+u.val)
  have sub : cos ⊆ supp q := by
    intro y hy; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    exact mem_supp.mpr ((inv _ u.property a).symm ▸ mem_supp.mp ha)
  have co : cos.card=8 := by
    dsimp [cos]; rw [Finset.card_image_of_injective _ (by intro u v e; exact Subtype.ext (add_left_cancel e)),Finset.card_univ,card]
  have seteq : cos=supp q := Finset.eq_of_subset_of_card_le sub (by rw [card_supp,hm,co])
  apply flat_of_translate K a
  intro y
  rw [←seteq]
  constructor
  · intro hy; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    rw [add_comm _ a,cancelY]; exact u.property
  · intro hy
    apply Finset.mem_image.mpr
    exact ⟨⟨y+a,hy⟩,Finset.mem_univ _,by change a+(y+a)=y; rw [add_comm y a,cancelY]⟩

end Binary60.Low
