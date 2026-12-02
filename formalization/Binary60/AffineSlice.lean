import Binary60.Distribution
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem affine_character {r : ℕ} {f : Word r → F} (d : degreeLE 1 f) :
    ∃ l : Word r, ∀ x, f x=dot x l+f 0 := by
  let g : Word r →+ F := {
    toFun := fun x => f x-f 0
    map_zero' := sub_self _
    map_add' := fun x y => by
      have h := d y x 0
      simp only [diff,zero_add] at h
      linear_combination h }
  let l := fun i => g (Pi.single i 1)
  refine ⟨l,?_⟩
  intro x
  have ex : (∑ i,Pi.single i (x i))=x := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  have eq := congrArg g ex
  rw [map_sum] at eq
  have coeff (i : Fin r) : g (Pi.single i (x i))=x i*l i := by
    rcases (by decide : ∀ u:F, u=0 ∨ u=1) (x i) with h|h <;> simp [h,l]
  simp_rw [coeff] at eq
  change dot x l=f x-f 0 at eq
  rw [eq]; ring

private theorem constant_of_units {r : ℕ} {f : Word r → F} (h : degreeLE 1 f)
    (basis : ∀ i, f (Pi.single i 1)=f 0) (z) : f z=f 0 := by
  obtain ⟨l,hl⟩ := affine_character h
  have zero (i : Fin r) : l i=0 := by
    have e := (hl (Pi.single i 1)).symm.trans (basis i)
    simpa [dot,Pi.single_apply] using e
  simp [hl z,dot,zero]

/-- Equation (8).  Two differences along U leave an affine function of the
index, which the unit slices force to be constant. -/
theorem slice_affine {k r} (q : Word k × Word r → F) (deg : degreeLE 3 q)
    (units : ∀ (i : Fin r) (x : Word k), q (x,Pi.single i 1)=q (x,0))
    (z : Word r) : ∃ l : Word k, ∀ x,
    q (x,z)-q (x,0)=dot x l+(q (0,z)-q (0,0)) := by
  apply affine_character (f:=fun x => q (x,z)-q (x,0))
  intro a b x
  let g := diff ((b,0):Word k × Word r) (diff (a,0) q)
  let f := fun y : Word r => g (x,y)
  have fd : degreeLE 1 f := by
    intro i j y
    have eq := deg (a,0) (b,0) (0,i) (0,j) (x,y)
    simpa only [diff,f,g,Prod.mk_add_mk,add_zero,zero_add] using eq
  have fu (i : Fin r) : f (Pi.single i 1)=f 0 := by
    simp only [f,g,diff,Prod.mk_add_mk,add_zero,units]
  have c := constant_of_units fd fu z
  simp only [f,g,diff,Prod.mk_add_mk,add_zero] at c
  simp only [diff]
  linear_combination c

theorem cubic_excess_parity {n} {x : Word n} (four : 4∣hammingNorm x) :
    cubic x=((excess x:ℤ):F) := by
  obtain ⟨w,hw⟩ := four
  have norm : excess x=(w:ℤ)-7 := by unfold excess; rw [hw]; push_cast; omega
  rw [norm,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  unfold cubic; rw [hw,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  have e : (7:F)=1 := by decide
  have b : ∀ t:F, 1+t=t-1 := by decide
  simpa only [e] using b (w:F)

end Binary60
