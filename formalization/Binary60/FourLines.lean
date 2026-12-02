import Binary60.ThreeSpectra
import Binary60.Configurations
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

namespace Frame
theorem decomposition {n r k} {C : BinaryCode n} {p : Fin n} (fr : Frame C p r)
    (e : Word k ≃ₗ[F] fr.kernelCode) (Y : Word r →ₗ[F] C) (sec : ∀ z,fr.eval (Y z)=(0,z))
    (c:C) (hc : c.val p=0) :
    ∃ z x, c=Y z+fr.embed (e x) := by
  let z := (fr.eval c).2
  have ev : fr.eval c=(0,z) := Prod.ext hc rfl
  have zero : fr.eval (c-Y z)=0 := by rw [map_sub,ev,sec,sub_self]
  obtain ⟨u,hu⟩ := fr.kernel_of_eval _ zero
  exact ⟨z,e.symm u,by rw [e.apply_symm_apply,hu]; abel⟩

theorem on_point {n} {C : BinaryCode n} {p : Fin n} (x : pointCut C p) : x.val p=0 := by
  obtain ⟨_,a,h,rfl⟩ := x
  change a ∈ (Submodule.span F {lincol C p}).dualCoannihilator at h
  rw [Submodule.mem_dualCoannihilator] at h
  exact h (lincol C p) (Submodule.subset_span (Set.mem_singleton _))

theorem three_high_bound {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 3)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4∣hammingNorm x.val)
    (no44 : A C 4=0) : A (pointCut C p) 3≤2 := by
  obtain ⟨e,zero,inside,outside⟩ := fr.three_basis hk hd four
  obtain ⟨Y,sec,unit⟩ := fr.normalize_three hk hd four e outside
  obtain ⟨K,spec,covi,covo⟩ := fr.three_spectra four e Y inside outside unit
  let T := fr.slice e Y
  have par := fr.three_parity four e Y zero unit
  have len := fr.kernel_param hk hd (Or.inr rfl)
  have all : 2*3+1+effective fr.kernelCode=60 := by omega
  have tot := fr.slice_sum (projective hk hd).1 (projective hk hd).2 four e Y sec
  have pwt : ∀ i : Fin 3, hammingNorm (ThreeBits.pair i)=2 ∧ ThreeBits.pair i≠0 ∧ ThreeBits.pair i i=0 := by decide
  have twt : hammingNorm ThreeBits.triple=3 := by decide
  have nt : ThreeBits.triple≠0 := by decide
  have low (i x) : 0≤T (ThreeBits.pair i) x ∧ T (ThreeBits.pair i) x≤2 :=
    ⟨(fr.slice_bounds hk hd four e Y sec _ (pwt i).2.1 x).1,
      fr.pair_slice_bounds hk hd four e Y sec _ (pwt i).2.1 i (pwt i).2.2 x⟩
  have st (i) : (∑ x,T (ThreeBits.pair i) x)=10 := by
    have h := tot (ThreeBits.pair i) all; rw [(pwt i).1] at h
    change (∑ x,fr.slice e Y (ThreeBits.pair i) x)=10; omega
  have ht : (∑ x,T ThreeBits.triple x)=18 := by
    have h := tot ThreeBits.triple all; rw [twt] at h; change (∑ x,fr.slice e Y ThreeBits.triple x)=18; omega
  have noc : Scalar.number (T ThreeBits.triple) 4=0 := by
    apply Finset.sum_eq_zero; intro x _
    apply if_neg; intro h
    have pos := count_of_excess four (Y ThreeBits.triple+fr.embed (e x)) (i:=4) h
    omega
  have cap := Scalar.high_from_sides T K spec par low st (fr.slice_bounds hk hd four e Y sec _ nt) ht covi covo noc
  let R := pointCut C p
  let S := Finset.univ.filter (fun x:Word 4 => T ThreeBits.triple x=3)
  let H := Finset.univ.filter (fun y:R => hammingNorm y.val=40)
  let image := fun x:Word 4 => (Y ThreeBits.triple+fr.embed (e x)).val
  have sub : H.image (fun y:R => y.val)⊆S.image image := by
    rintro _ hm
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
    have wy := (Finset.mem_filter.mp hy).2
    obtain ⟨c,_,he⟩ := y.property
    change c.val=y.val at he
    have cp : c.val p=0 := by rw [he]; exact on_point y
    obtain ⟨z,x,ext⟩ := fr.decomposition e Y sec c cp
    have w : T z x=3 := by
      change excess (Y z+fr.embed (e x)).val=3
      rw [←ext,he]; unfold excess; rw [wy]; decide
    have zn : z≠0 := by
      intro hz; subst z; have h := zero x
      change excess ((Y 0)+fr.embed (e x)).val=3 at w
      rw [map_zero,zero_add] at w
      change excess (0+fr.encoder e x)=_ at h
      rw [zero_add] at h
      change excess (fr.encoder e x)=3 at w
      split_ifs at h <;> omega
    have full : z=ThreeBits.triple := by
      funext i; change z i=1
      rcases (by decide : ∀ a:F,a=0 ∨ a=1) (z i) with b|b
      · have d := fr.pair_slice_bounds hk hd four e Y sec z zn i b x
        change T z x≤2 at d; omega
      · exact b
    subst z
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩,
      (congrArg Subtype.val ext.symm).trans he⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at le
  have sc : (S.card:ℤ)=Scalar.number (T ThreeBits.triple) 3 := by
    simp only [S,Scalar.number,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  change (H.card:ℤ)≤2
  omega

theorem four_lines_weak (w8 : W8) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4∣hammingNorm x.val) :
    ((A C 3=10 ∧ A C 4=1) ∨ (12≤A C 3 ∧ A C 3≤14 ∧ A C 4=0)) ∧
      ∃ p,Nonempty (Frame C p 4) := by
  have cs := candidates_six_weak w8 hk hd four
  have lb := (distribution hk hd four).2.2.2
  obtain ⟨p,h⟩ := exists_pencil3 hk hd (by omega)
  obtain ⟨fr⟩ := frame_of_degree h
  have g := five_block_bound_weak w8 hk hd four p (by unfold valency; exact_mod_cast h) (fr.three_high_bound hk hd four)
  obtain ⟨q,d⟩ := exists_pencil4_weak w8 hk hd four g.2
  exact ⟨g.1,q,frame_of_degree d⟩

theorem four_lines (kt : KT) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4∣hammingNorm x.val) :
    ((A C 3=10 ∧ A C 4=1) ∨ (12≤A C 3 ∧ A C 3≤14 ∧ A C 4=0)) ∧
      ∃ p,Nonempty (Frame C p 4) :=
  four_lines_weak (W8_of_KT kt) hk hd four

end Frame
end Binary60
