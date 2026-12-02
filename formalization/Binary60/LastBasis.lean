import Binary60.LastSums
import Binary60.SevenRows
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Frame
theorem six_eight_basis {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 4)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4∣hammingNorm x.val) (l : effective fr.kernelCode=50) :
    ∃ e : Word 3 ≃ₗ[F] fr.kernelCode,
      (∀ x, sliceT (fr.encoder e) 0 x=(if x=0 then -7 else 0)+(if x=Fin.cons 1 (0:Word 2) then 1 else 0)) ∧
      (∀ a:Word 2, a≠0 → mult (fr.encoder e) (Fin.cons 0 a)=6) ∧
      (∀ a:Word 2, mult (fr.encoder e) (Fin.cons 1 a)=8) := by
  have r : rank fr.kernelCode=3 := (fr.independent hk hd (by decide)).2
  obtain ⟨w,s⟩ := short_simplex r (fr.kernel_distance hd) (fr.kernel_four four) (Or.inr (Or.inr (Or.inl ⟨rfl,l⟩)))
  rw [l] at s
  obtain ⟨v,hn,hv⟩ := unique_32 (show wordCount fr.kernelCode 32=1 by omega)
  obtain ⟨e,hit⟩ := adapted_basis (k:=2) r v hn
  let z : Word 3 := Fin.cons 1 0
  have n : z≠0 := cons_ne (Or.inl (by decide))
  have wt (x:Word 3) (ne:x≠0) : hammingNorm (e x).val=if x=z then 32 else 28 := by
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
    change 2^3*fiberSum (fr.encoder e) 0 (Fin.cons 0 a)=8*(7-sign (dot (Fin.cons 0 a) (Fin.cons 1 (0:Word 2)))) at s
    rw [mult_zero_sign,Quotient.dot_cons] at s; simp [dot,sign] at s; omega
  · intro a
    have s := spec (Fin.cons 1 a) (cons_ne (Or.inl (by decide)))
    change 2^3*fiberSum (fr.encoder e) 0 (Fin.cons 1 a)=8*(7-sign (dot (Fin.cons 1 a) (Fin.cons 1 (0:Word 2)))) at s
    rw [mult_zero_sign,Quotient.dot_cons] at s; simp [dot,sign] at s; omega


theorem no_length49 {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 4)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C,4∣hammingNorm x.val)
    (l : effective fr.kernelCode=49) : False := by
  have r : rank fr.kernelCode=3 := (fr.independent hk hd (by decide)).2
  let e : Word 3 ≃ₗ[F] fr.kernelCode := (Module.finBasisOfFinrankEq F fr.kernelCode r).equivFun.symm
  obtain ⟨w,num⟩ := short_simplex r (fr.kernel_distance hd) (fr.kernel_four four) (Or.inr (Or.inr (Or.inr ⟨rfl,l⟩)))
  rw [l] at num
  have zbase (x:Word 3) : sliceT (fr.encoder e) 0 x=if x=0 then -7 else 0 := by
    by_cases h : x=0
    · simp [h,sliceT,excess_zero]
    have en : e x≠0 := fun he => h (e.injective (he.trans e.map_zero.symm))
    have lo : hammingNorm (e x).val=28 := by
      rcases w (e x) en with hl|hh
      · exact hl
      have pos : 0<wordCount fr.kernelCode 32 := Finset.card_pos.mpr ⟨e x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
      omega
    rw [if_neg h]; unfold sliceT; rw [zero_add]; change ((hammingNorm (e x).val:ℤ)-28)/4=0; rw [lo]; decide
  obtain ⟨Y,sec⟩ := fr.section_exists (fr.independent hk hd (by decide)).1
  have init := (fr.last_sums hk hd four e Y sec).2
  have uw : ∀ i:Fin 4,(Pi.single i (1:F):Word 4)≠0 ∧ hammingNorm (Pi.single i (1:F):Word 4)=1 := by decide
  have atunit (i : Fin 4) := single_mass (fr.slice e Y (Pi.single i 1))
    (fun x => (fr.slice_bounds hk hd four e Y sec _ (uw i).1 x).1)
    (by simpa [l,(uw i).2] using init _ (uw i).1)
  choose off hoff using atunit
  let V := translateSection fr e Y off
  have vs := translate_sec fr e Y off sec
  let T := fr.slice e V
  let H := rowHist (fr.encoder e) (C.subtype.comp V)
  have unit (i : Fin 4) (x : Word 3) : T (Pi.single i 1) x=deltaZero x := by
    change fr.slice e (translateSection fr e Y off) _ x=_
    rw [translate_unit,hoff]; simp [deltaZero]
  have base (x:Word 3) : T 0 x=if x=0 then -7 else 0 := by
    change sliceT (fr.encoder e) (V 0).val x=_
    rw [map_zero]; exact zbase x
  have link := fr.last_link four e V
  have mass (a:Word 3) (na:a≠0) : (∑ u,H a u)=7 := by
    have s := link 0 a na
    change walsh (T 0) a= -walsh (H a) 0 at s
    rw [FourBits.walsh_zero] at s
    have eq : walsh (T 0) a= -7 := by simp [walsh,base,ite_mul,dot,sign]
    omega
  let E := (fr.embed.comp e.toLinearMap).coprod V
  let q := fun w : Word 3 × Word 4 => cubic (E w).val
  have deg : degreeLE 3 q := degree_comp (q:=fun y:C => cubic y.val) E.toAddMonoidHom 3 (cubic_degree four)
  have qt (x z) : q (x,z)=(T z x:F) := by
    have eq : E (x,z)=V z+fr.embed (e x) := add_comm _ _
    dsimp only [q]; rw [eq]; exact cubic_excess_parity (four _)
  have rz (x) : q (x,0)=(if x=0 then 1 else 0) := by
    rw [qt,base]; split <;> decide
  have uq (i : Fin 4) (x:Word 3) : q (x,Pi.single i 1)=q (x,0) := by
    rw [qt,rz,unit]; unfold deltaZero; split <;> decide
  have sums := (fr.last_sums hk hd four e V vs).2
  have bounds (z : Word 4) (nz:z≠0) (x) := fr.slice_bounds hk hd four e V vs z nz x
  apply Last.seven_rows T H (hist_nonneg _ _) mass link
  · intro z nz light
    have sum : (∑ x,T z x)=1 := by simpa [l,light,T] using sums z nz
    obtain ⟨u,hu⟩ := single_mass (T z) (fun x => (bounds z nz x).1) sum
    obtain ⟨v,hv⟩ := slice_affine q deg uq z
    have ident : ∀ a b:Word 3,∀ c:F,(∀ x:Word 3, (if x=a then (1:F) else 0)-(if x=0 then 1 else 0)=dot x b+c) → a=0 := by decide
    have u0 := ident u v (q (0,z)-q (0,0)) (fun x => by
      have h := hv x; rw [rz,qt,hu] at h; simpa only [Int.cast_ite,Int.cast_one,Int.cast_zero] using h)
    subst u; exact hu
  · intro z heavy
    have nz : z≠0 := by rintro rfl; simp at heavy
    exact ⟨fun x => (bounds z nz x).1,by simpa [T,l,show ¬hammingNorm z≤2 by omega] using sums z nz⟩
end Frame
end Binary60
