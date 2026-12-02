import Binary60.Augment
import Binary60.AffineSlice
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem bit_fibers {k n} (f : Word k →ₗ[F] Word n) (y : Word n) (a : Word k) :
    let m := fun b:F => (mult (augment f y) (Fin.cons b a):ℤ)
    (mult f a:ℤ)=m 0+m 1 ∧ fiberSum f y a=m 0-m 1 := by
  have pt (j : Fin n) : let d := fun b:F => if mask (augment f y) j=Fin.cons b a then (1:ℤ) else 0
    (if mask f j=a then (1:ℤ) else 0)=d 0+d 1 ∧
    (if mask f j=a then sign (y j) else 0)=d 0-d 1 := by
    have eq (b:F) : mask (augment f y) j=Fin.cons b a ↔ y j=b ∧ mask f j=a := by
      rw [augment_cons]; constructor
      · intro h; exact ⟨congrFun h 0,congrArg Fin.tail h⟩
      · rintro ⟨e,h⟩; rw [e,h]
    dsimp only
    by_cases h : mask f j=a <;> rcases (by decide : ∀ t:F,t=0 ∨ t=1) (y j) with u|u <;> simp [eq,h,u,sign]
  simp only [fiberSum,mult,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact ⟨Finset.sum_congr rfl (fun j _ => (pt j).1),Finset.sum_congr rfl (fun j _ => (pt j).2)⟩

theorem cons_ne {k} {a:F} {x:Word k} (h : a≠0 ∨ x≠0) : (Fin.cons a x : Word (k+1))≠0 := by
  intro eq
  rcases h with u|v
  · exact u (congrFun eq 0)
  · exact v (congrArg Fin.tail eq)

/-- A nonnegative integral function of total one is a point indicator. -/
theorem single_mass {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℤ) (nn : ∀ x,0≤f x)
    (one : (∑ x,f x)=1) : ∃ u, ∀ x,f x=if x=u then 1 else 0 := by
  have pos : ∃ x,0<f x := by
    by_contra! h
    have zero (x) : f x=0 := le_antisymm (h x) (nn x)
    simp [zero] at one
  obtain ⟨u,hu⟩ := pos
  have ub := Finset.single_le_sum (s:=Finset.univ) (fun x _ => nn x) (Finset.mem_univ u)
  have e : f u=1 := by omega
  have erase := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ u)
  rw [e,one] at erase
  have eq : (∑ x ∈ Finset.univ.erase u,f x)=0 := by omega
  refine ⟨u,fun x => ?_⟩
  by_cases h : x=u
  · simp [h,e]
  rw [if_neg h]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nn x)).mp eq x (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

theorem paired_unit {k} (T : Word (k+1) → ℤ) (non : ∀ x,0≤T x) (sum : (∑ x,T x)=2)
    (outer : ∀ a:Word k, walsh T (Fin.cons 1 a)=0) :
    ∃ u : Word k, ∀ x, T x=if Fin.tail x=u then 1 else 0 := by
  have zeroModes (a) : walsh (Quotient.pairDiff T) a=0 := (Quotient.transform_pair T a).2.trans (outer a)
  have eq (x : Word k) : T (Fin.cons 0 x)=T (Fin.cons 1 x) := by
    have inv := walsh_inversion (Quotient.pairDiff T) x
    change (∑ a,walsh (Quotient.pairDiff T) a*sign (dot x a))=2^k*Quotient.pairDiff T x at inv
    simp only [zeroModes,zero_mul,Finset.sum_const_zero,zero_eq_mul,pow_ne_zero _ (by decide : (2:ℤ)≠0),
      false_or] at inv
    exact sub_eq_zero.mp inv
  rw [Quotient.sum_cons] at sum
  have one : (∑ x:Word k,T (Fin.cons 1 x))=1 := by
    simp_rw [eq] at sum; rw [Finset.sum_add_distrib] at sum; omega
  obtain ⟨u,hu⟩ := single_mass _ (fun x => non (Fin.cons 1 x)) one
  refine ⟨u,fun x => ?_⟩
  rw [←tail_eta x]
  rcases (by decide : ∀ t:F,t=0 ∨ t=1) (x 0) with z|z <;> rw [z] <;> first | exact (eq _).trans (hu _) | exact hu _

namespace Frame
theorem three_basis {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 3)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4∣hammingNorm x.val) :
    ∃ e : Word 4 ≃ₗ[F] fr.kernelCode,
      (∀ x, sliceT (fr.encoder e) 0 x=(if x=0 then -7 else 0)+(if x=Fin.cons 1 (0:Word 3) then 1 else 0)) ∧
      (∀ a:Word 3, a≠0 → mult (fr.encoder e) (Fin.cons 0 a)=3) ∧
      (∀ a:Word 3, mult (fr.encoder e) (Fin.cons 1 a)=4) := by
  have par := fr.kernel_param hk hd (Or.inr rfl)
  obtain ⟨r,l⟩ : rank fr.kernelCode=4 ∧ effective fr.kernelCode=53 := by omega
  obtain ⟨w,s⟩ := short_simplex r (fr.kernel_distance hd) (fr.kernel_four four) (Or.inl ⟨rfl,l⟩)
  rw [l] at s
  obtain ⟨v,hn,hv⟩ := unique_32 (show wordCount fr.kernelCode 32=1 by omega)
  obtain ⟨e,hit⟩ := adapted_basis (k:=3) r v hn
  let z : Word 4 := Fin.cons 1 0
  have n : z≠0 := cons_ne (Or.inl (by decide))
  have wt (x:Word 4) (ne:x≠0) : hammingNorm (e x).val=if x=z then 32 else 28 := by
    by_cases h : x=z
    · rw [if_pos h]; exact (hv _).mpr (h ▸ hit)
    rw [if_neg h]
    rcases w (e x) (fun eq => ne (e.injective (eq.trans e.map_zero.symm))) with lo|hi
    · exact lo
    · exact (h (e.injective (((hv _).mp hi).trans hit.symm))).elim
  obtain ⟨pt,spec⟩ := unique_slice e z n wt (fr.kernel_four four)
  refine ⟨e,pt,?_,?_⟩
  · intro a ha
    have s := spec (Fin.cons 0 a) (cons_ne (Or.inr ha))
    change 2^4*fiberSum (fr.encoder e) 0 (Fin.cons 0 a)=8*(7-sign (dot (Fin.cons 0 a) (Fin.cons 1 (0:Word 3)))) at s
    rw [mult_zero_sign,Quotient.dot_cons] at s; simp [dot,sign] at s; omega
  · intro a
    have s := spec (Fin.cons 1 a) (cons_ne (Or.inl (by decide)))
    change 2^4*fiberSum (fr.encoder e) 0 (Fin.cons 1 a)=8*(7-sign (dot (Fin.cons 1 a) (Fin.cons 1 (0:Word 3)))) at s
    rw [mult_zero_sign,Quotient.dot_cons] at s; simp [dot,sign] at s; omega

end Frame
end Binary60
