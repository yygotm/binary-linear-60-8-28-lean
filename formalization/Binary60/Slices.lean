import Binary60.Divisibility
import Binary60.Local
namespace Binary60
open BinaryBasics CodeArithmetic Binary58
open scoped BigOperators Classical

/-- A coordinate functional in binary message coordinates. -/
def mask {k n : ℕ} (f : Word k →ₗ[F] Word n) (j : Fin n) : Word k :=
  fun i => f (Pi.single i 1) j

theorem eval_mask {k n : ℕ} (f : Word k →ₗ[F] Word n) (j : Fin n) (x : Word k) :
    f x j = dot x (mask f j) := by
  classical
  have hx : (∑ i, x i • Pi.single i (1:F))=x := by
    ext a; simp [Finset.sum_apply,Pi.single_apply,smul_ite]
  conv_lhs => rw [←hx,map_sum]
  simp [dot,mask,Finset.sum_apply,map_smul]

def sliceT {k n : ℕ} (f : Word k →ₗ[F] Word n) (y : Word n) (x : Word k) : ℤ :=
  excess (y+f x)

noncomputable def fiberSum {k n : ℕ} (f : Word k →ₗ[F] Word n) (y : Word n) (ξ : Word k) : ℤ :=
  ∑ j, if mask f j=ξ then sign (y j) else 0

/-- (4) and (7) share this unnormalized Walsh identity, including the constant mode. -/
theorem slice_transform {k n : ℕ} (f : Word k →ₗ[F] Word n) (y : Word n)
    (four : ∀ x, 4 ∣ hammingNorm (y+f x)) (ξ : Word k) :
    8*walsh (sliceT f y) ξ =
      (if ξ=0 then ((n:ℤ)-56)*2^k else 0) - 2^k*fiberSum f y ξ := by
  classical
  have pt (x : Word k) : 8*sliceT f y x=(n:ℤ)-56-∑ j, sign (y j)*sign (dot x (mask f j)) := by
    have h := signed_univ (y+f x)
    simp only [signed,Pi.add_apply,sign_add,eval_mask] at h
    have hw := weight_eq (four x)
    dsimp [sliceT]; linarith only [h,hw]
  have ortho (j : Fin n) :
      (∑ x : Word k, sign (dot x (mask f j))*sign (dot ξ x)) =
        if mask f j=ξ then (2:ℤ)^k else 0 := by
    simp_rw [dot_comm ξ _,←sign_add,←dot_add_right]
    simp only [char_orthogonal,CodeArithmetic.add_eq_zero_iff_eq]
  have prod (x : Word k) : 8*(sliceT f y x*sign (dot ξ x)) =
      ((n:ℤ)-56)*sign (dot ξ x) -
        ∑ j, sign (y j)*(sign (dot x (mask f j))*sign (dot ξ x)) := by
    rw [←mul_assoc,pt,sub_mul,Finset.sum_mul]; simp only [mul_assoc]
  unfold walsh
  rw [Finset.mul_sum]
  simp_rw [prod]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_comm]
  simp_rw [← Finset.mul_sum,ortho]
  have ortho0 : (∑ x : Word k, sign (dot ξ x))=if ξ=0 then (2:ℤ)^k else 0 := by
    simp_rw [dot_comm ξ _]; exact char_orthogonal ξ
  rw [ortho0]
  simp only [fiberSum,Finset.mul_sum,mul_ite,mul_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _; split <;> ring

/-- Shortening by a space of coordinate functionals. -/
noncomputable def cut {n : ℕ} (C : BinaryCode n) (W : Submodule F (Module.Dual F C)) : BinaryCode n :=
  W.dualCoannihilator.map C.subtype

theorem rank_cut {n : ℕ} (C : BinaryCode n) (W : Submodule F (Module.Dual F C)) :
    Module.finrank F W + rank (cut C W)=rank C := by
  have eq : rank (cut C W)=Module.finrank F W.dualCoannihilator :=
    (Submodule.equivMapOfInjective C.subtype C.subtype_injective W.dualCoannihilator).finrank_eq.symm
  rw [eq]; exact Subspace.finrank_add_finrank_dualCoannihilator_eq W

theorem cut_distance {n d : ℕ} {C : BinaryCode n} (W : Submodule F (Module.Dual F C))
    (hd : HasMinDistanceAtLeast C d) : HasMinDistanceAtLeast (cut C W) d := by
  rintro _ ⟨x,hx,rfl⟩; exact hd _ x.property

theorem cut_zero {n : ℕ} (C : BinaryCode n) (W : Submodule F (Module.Dual F C)) (j : Fin n) :
    (∀ x : cut C W, x.val j=0) ↔ lincol C j∈W := by
  conv_rhs => rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W)]
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h y hy; exact h ⟨y.val,y,hy,rfl⟩
  · rintro h ⟨_,y,hy,rfl⟩; exact h y hy

theorem cut_length {n : ℕ} (C : BinaryCode n) (W : Submodule F (Module.Dual F C)) :
    effective (cut C W) + (Finset.univ.filter (fun j => lincol C j∈W)).card=n := by
  have pair (i : Fin n) : (if ∃ x : cut C W, x.val i≠0 then 1 else 0) +
      (if lincol C i∈W then 1 else 0 : ℕ)=1 := by
    by_cases h : lincol C i∈W
    · have hh := (cut_zero C W i).2 h
      simp [h,hh]
    · have hh := mt (cut_zero C W i).1 h
      push_neg at hh
      simp [h,hh]
  rw [effective,Finset.card_filter,←Finset.sum_add_distrib]
  simp_rw [pair]; simp
end Binary60
