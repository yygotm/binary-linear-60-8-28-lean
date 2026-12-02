import Binary60.Short
import Binary60.Planes
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem active_signed {n : ℕ} (C : BinaryCode n) (x : C) :
    signed (active C) x.val = (effective C:ℤ)-2*(hammingNorm x.val:ℤ) := by
  have bits : (∑ i ∈ active C, ((x.val i).val:ℤ)) = ∑ i, ((x.val i).val:ℤ) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ h
    have z : x.val i = 0 := by
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hn⟩)
    simp [z]
  simp only [signed,signed_bit,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,mul_one,active_card,bits,norm_eq_sum,Nat.cast_sum]

theorem mean_weight {n : ℕ} (C : BinaryCode n) :
    2*(∑ x : C,(hammingNorm x.val:ℤ))=(Fintype.card C:ℤ)*(effective C:ℤ) := by
  have zero : (∑ x : C,signed (active C) x.val)=0 := by
    unfold signed; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hi).2
    have ne : column C i≠0 := fun he => hx (DFunLike.congr_fun he x)
    exact (char_sum (column C i)).trans (if_neg ne)
  simp_rw [active_signed] at zero
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at zero
  linarith

theorem short_at_effective {n : ℕ} {C : BinaryCode n} (hk : rank C=6) (hd : HasMinDistanceAtLeast C 28)
    (he : effective C=57) (four : ∀ x : C, 4 ∣ hammingNorm x.val) (x : C) (hx : x≠0) :
    0 ≤ excess x.val ∧ excess x.val ≤ 2 := by
  let E := (compressMap C).range
  have er : rank E=6 := (LinearMap.finrank_range_of_inj (compress_injective C)).trans hk
  have ef : ∀ z:E, 4 ∣ hammingNorm z.val := by rintro ⟨_,y,rfl⟩; rw [compress_weight]; exact four _
  let y : E := ⟨_,x,rfl⟩
  have hy : y≠0 := by
    intro hz; apply hx; apply compress_injective C
    exact (congrArg Subtype.val hz).trans (map_zero (compressMap C)).symm
  have ex : ∃ E : BinaryCode (effective C), rank E=6 ∧ HasMinDistanceAtLeast E 28 ∧ full E ∧
      (∀ z : E, 4 ∣ hammingNorm z.val) ∧ ∃ z : E, z≠0 ∧ hammingNorm z.val=hammingNorm x.val :=
    ⟨E,er,compress_distance hd,compress_full C,ef,y,hy,compress_weight C x⟩
  rw [he] at ex
  obtain ⟨E,r,d,f,v,z,hn,hw⟩ := ex
  have b := short_spectrum r d f v z hn
  simpa only [excess,hw] using b

set_option maxHeartbeats 1500000 in
theorem short_distribution_weak (weights : ∀ f : Word 6 → F, degreeLE 3 f → 0 < mass f → mass f < 16 →
    mass f ∈ ({8,12,14} : Finset ℕ)) {n : ℕ} {C : BinaryCode n} (hk : rank C=6)
    (hd : HasMinDistanceAtLeast C 28) (he : effective C=57)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) :
    A C 0=48+A C 2 ∧ A C 1=15-2*A C 2 ∧
    (A C 2=0 ∨ A C 2=1 ∨ A C 2=2 ∨ A C 2=4) ∧ dup C (active C)=3+A C 2 := by
  let ws : Finset ℕ := {0,28,32,36}
  have hs (x : C) : hammingNorm x.val ∈ ws := by
    by_cases z : x=0
    · simp [ws,z]
    have b := short_at_effective hk hd he four x z
    have w := weight_eq (four x)
    simp only [ws,Finset.mem_insert,Finset.mem_singleton]
    omega
  have tab (f : ℕ → ℤ) : ∑ w ∈ ws,f w=f 0+f 28+f 32+f 36 := by simp [ws,add_assoc]
  have sz : Fintype.card C=64 := by rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=6 from hk]; decide
  have t₀ := count_total C ws hs
  have t₁ := mean_weight C
  rw [sum_on_weights C ws hs (fun w => (w:ℤ)),tab,sz,he] at t₁
  rw [tab,hk] at t₀
  simp only [count_zero] at t₀ t₁
  let e : Word 6 ≃ₗ[F] C := (Module.finBasisOfFinrankEq F C hk).equivFun.symm
  let q := fun y : Word 6 => cubic (e y).val
  have d : degreeLE 3 q := degree_comp (q:=fun x : C => cubic x.val) e.toLinearMap.toAddMonoidHom 3 (cubic_degree four)
  have m := mass_equiv e.toEquiv (fun x : C => cubic x.val) (f:=q) (fun _ => rfl)
  have mq : (mass q:ℤ)=1+A C 1 := by
    rw [m]; simp only [mass,Nat.cast_sum]
    let f := fun w : ℕ => (((1:F)+(w/4:ℕ)).val:ℤ)
    change (∑ x : C, f (hammingNorm x.val))=_
    rw [sum_on_weights C ws hs,tab]
    simp only [show f 0=1 by decide,show f 28=0 by decide,show f 32=1 by decide,
      show f 36=0 by decide,count_zero,Nat.cast_one,zero_mul,one_mul,add_zero]
  have t₂ := signed_second C (active C)
  simp_rw [active_signed,he] at t₂
  norm_num1 at t₂
  rw [sum_on_weights C ws hs (fun w => (57-2*(w:ℤ))^2),tab,active_card,he,hk,count_zero] at t₂
  change (mass q:ℤ)=1+(wordCount C 32:ℤ) at mq
  change (wordCount C 28:ℤ)=48+wordCount C 36 ∧ (wordCount C 32:ℤ)=15-2*wordCount C 36 ∧
    ((wordCount C 36:ℤ)=0 ∨ (wordCount C 36:ℤ)=1 ∨ (wordCount C 36:ℤ)=2 ∨ (wordCount C 36:ℤ)=4) ∧ dup C (active C)=3+(wordCount C 36:ℤ)
  norm_num1 at t₀ t₁ t₂
  have choices : mass q=8 ∨ mass q=12 ∨ mass q=14 ∨ mass q=16 := by
    by_cases h : mass q < 16
    · have hit := weights q d (by omega) h
      simp only [Finset.mem_insert,Finset.mem_singleton] at hit
      exact hit.imp_right (fun h => h.imp_right Or.inl)
    · omega
  omega

theorem short_distribution (kt : KT) {n : ℕ} {C : BinaryCode n} (hk : rank C=6)
    (hd : HasMinDistanceAtLeast C 28) (he : effective C=57)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) :
    A C 0=48+A C 2 ∧ A C 1=15-2*A C 2 ∧
    (A C 2=0 ∨ A C 2=1 ∨ A C 2=2 ∨ A C 2=4) ∧ dup C (active C)=3+A C 2 :=
  short_distribution_weak (kt_weights6 kt) hk hd he four
end Binary60
