import Binary60.Frame
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem tail_eta {k} (z : Word (k+1)) : Fin.cons (z 0) (Fin.tail z)=z := by
  ext i; exact Fin.cases rfl (fun j => rfl) i

/-- A basis whose first vector is a prescribed nonzero codeword. -/
theorem adapted_basis {n k} {R : BinaryCode n} (hk : rank R=k+1) (v:R) (hv:v≠0) :
    ∃ e : Word (k+1) ≃ₗ[F] R, e (Fin.cons 1 0)=v := by
  obtain ⟨i,hi⟩ := coordinate_one hv
  let l := lincol R i
  have lv : l v=1 := (by decide : ∀ u:F, u≠0 → u=1) _ hi
  have ln : l≠0 := fun h => hi (DFunLike.congr_fun h v)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero ln
  have rk : Module.finrank F l.ker=k := by change Module.finrank F R=k+1 at hk; omega
  letI : Module.Free F l.ker := Module.Free.of_divisionRing F l.ker
  let b : Word k ≃ₗ[F] l.ker := (Module.finBasisOfFinrankEq F l.ker rk).equivFun.symm
  let f : Word (k+1) →ₗ[F] R := {
    toFun := fun x => x 0 • v+(b (Fin.tail x)).val
    map_add' := fun x y => by
      change (x 0+y 0) • v+(b (Fin.tail x+Fin.tail y)).val=_
      rw [add_smul,map_add]; change _+(_+_)=(_+_)+(_+_); abel
    map_smul' := fun a x => by
      change (a*x 0) • v+(b (a • Fin.tail x)).val=_
      rw [map_smul,smul_add,smul_smul]; rfl }
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change x 0 • v+(b (Fin.tail x)).val=0 at hx
    have ev := congrArg l hx
    simp only [map_add,map_smul,lv,smul_eq_mul,mul_one,show l (b (Fin.tail x)).val=0 from (b _).property,
      add_zero,map_zero] at ev
    rw [ev,zero_smul,zero_add] at hx
    have t := b.injective ((Subtype.ext hx).trans b.map_zero.symm)
    rw [←tail_eta x,ev,t]; ext j; exact Fin.cases rfl (fun _ => rfl) j
  have surj : Function.Surjective f := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]; exact hk.symm))
  refine ⟨LinearEquiv.ofBijective f ⟨inj,surj⟩,?_⟩
  change (1:F) • v+(b 0).val=v
  simp

namespace Frame
variable {n r : ℕ} {C : BinaryCode n} {p : Fin n} (fr : Frame C p r)

theorem kernel_le : fr.kernelCode≤C := by rintro _ ⟨x,h,rfl⟩; exact x.property

noncomputable def embed := Submodule.inclusion fr.kernel_le

theorem eval_embed (u : fr.kernelCode) : fr.eval (fr.embed u)=0 := by
  obtain ⟨_,x,h,rfl⟩ := u
  exact h

theorem kernel_of_eval (x:C) (h : fr.eval x=0) : ∃ u:fr.kernelCode, fr.embed u=x :=
  ⟨⟨x.val,x,h,rfl⟩,rfl⟩

theorem section_exists (surj : Function.Surjective fr.eval) :
    ∃ Y : Word r →ₗ[F] C, ∀ z, fr.eval (Y z)=(0,z) := by
  obtain ⟨g,hg⟩ := fr.eval.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let f := g.comp (LinearMap.inr F F (Word r))
  refine ⟨f,fun z => ?_⟩
  exact LinearMap.congr_fun hg (0,z)

noncomputable def slice {k} (e : Word k ≃ₗ[F] fr.kernelCode) (Y : Word r →ₗ[F] C) (z : Word r) :=
  sliceT (C.subtype.comp (fr.embed.comp e.toLinearMap)) (Y z).val

theorem slice_eq {k} (e : Word k ≃ₗ[F] fr.kernelCode) (Y : Word r →ₗ[F] C) (z : Word r) (x : Word k) :
    fr.slice e Y z x=excess ((Y z)+fr.embed (e x)).val := rfl

theorem eval_slice {k} (e : Word k ≃ₗ[F] fr.kernelCode) (Y : Word r →ₗ[F] C)
    (sec : ∀ z,fr.eval (Y z)=(0,z)) (z : Word r) (x : Word k) :
    fr.eval ((Y z)+fr.embed (e x))=(0,z) := by rw [map_add,sec,eval_embed,add_zero]

theorem slice_bounds {C : BinaryCode 60} {p : Fin 60} {r k} (fr : Frame C p r)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    (e : Word k ≃ₗ[F] fr.kernelCode) (Y : Word r →ₗ[F] C)
    (sec : ∀ z,fr.eval (Y z)=(0,z)) (z : Word r) (hz : z≠0) (x : Word k) :
    0≤fr.slice e Y z x ∧ fr.slice e Y z x≤4 := by
  rw [fr.slice_eq]
  apply excess_bounds hk hd four (Y z+fr.embed (e x))
  intro h; apply hz
  have v := fr.eval_slice e Y sec z x; rw [h,map_zero] at v
  exact (congrArg Prod.snd v).symm

private theorem pivot_short {C : BinaryCode 60} {p i j : Fin 60}
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    (ij : i<j) (rel : lincol C i+lincol C j=lincol C p)
    (y:C) (hn:y≠0) (h1:y.val p=0) (h2:y.val i=0) : excess y.val≤2 := by
  have eq := (line_equation C i j p).mpr rel
  have b : y.val j=0 := by
    have v : y.val i+y.val j=y.val p := DFunLike.congr_fun rel y
    simpa only [h1,h2,zero_add] using v
  have bad (a) (e : lincol C a=0) : False := (projective hk hd).1 a (by ext x; exact DFunLike.congr_fun e x)
  have ni : i≠p := by rintro rfl; apply bad j; exact add_left_cancel (rel.trans (add_zero _).symm)
  have nj : j≠p := by rintro rfl; apply bad i; exact add_right_cancel (rel.trans (zero_add _).symm)
  have take (a d t : Fin 60) (l : IsLine C a d t) (va : y.val a=0) (vd : y.val d=0) : excess y.val≤2 := by
    let R := cut C (plane C a d)
    have m : y∈(plane C a d).dualCoannihilator := by
      rw [Submodule.mem_dualCoannihilator]; rintro _ ⟨x,rfl⟩
      change x 0*y.val a + x 1*y.val d=0; simp [va,vd]
    let w : R := ⟨y.val,y,m,rfl⟩
    obtain ⟨r,s⟩ := plane_cut hk hd l
    exact (short_at_effective r (cut_distance _ hd) s (cut_four _ four) w
      (fun h => hn (Subtype.ext (congrArg (fun z:R => z.val) h)))).2
  rcases lt_or_gt_of_ne ni with ni|ni
  · rcases lt_or_gt_of_ne nj with nj|nj
    · exact take i j p ⟨ij,nj,eq⟩ h2 b
    · exact take i p j ⟨ni,nj,by simpa [add_comm,add_assoc,add_left_comm] using eq⟩ h2 h1
  · exact take p i j ⟨ni,ij,by simpa [add_comm,add_assoc,add_left_comm] using eq⟩ h1 h2

theorem pair_slice_bounds {C : BinaryCode 60} {p : Fin 60} {r k} (fr : Frame C p r)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    (e : Word k ≃ₗ[F] fr.kernelCode) (Y : Word r →ₗ[F] C) (sec : ∀ z,fr.eval (Y z)=(0,z))
    (z : Word r) (hz:z≠0) (j : Fin r) (bit:z j=0) (x : Word k) : fr.slice e Y z x≤2 := by
  let y := Y z+fr.embed (e x)
  have h := fr.eval_slice e Y sec z x
  have hy : y≠0 := by intro he; change fr.eval y=_ at h; rw [he,map_zero] at h; exact hz (congrArg Prod.snd h).symm
  have vp : y.val p=0 := congrArg Prod.fst h
  have va : y.val (fr.side j false)=0 := (congrArg (fun a:F × Word r => a.2 j) h).trans bit
  exact pivot_short hk hd four (Finset.mem_filter.mp (fr.member j)).2.1 (fr.relation j false) y hy vp va

end Frame
end Binary60
