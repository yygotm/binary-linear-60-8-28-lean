import Binary60.W8Raw
import Binary60.W8Layer
namespace Binary60.Low
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private theorem affine_add {g : Y→F} (h : degreeLE 1 g) (x y : Y) :
    g (x+y)-g 0=(g x-g 0)+(g y-g 0) := by
  have t := h y x 0
  simp only [diff,zero_add] at t
  linear_combination t

private def slope (L : Fin 3→Y→F) (h : ∀ i,degreeLE 1 (L i)) : Y →ₗ[F] X where
  toFun y i := L i y-L i 0
  map_add' x y := funext (fun i => affine_add (h i) x y)
  map_smul' r x := by rcases bitCases r with rfl|rfl <;> ext i <;> simp

private def shear (L : Y →ₗ[F] X) : (X×Y) ≃ₗ[F] (X×Y) where
  toFun p := (p.1+L p.2,p.2)
  invFun p := (p.1-L p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_comm,add_left_comm,add_assoc]
  map_smul' r p := by ext <;> simp [smul_add]

private theorem delta_poly (x : X) : delta x=(1+x 0)*(1+x 1)*(1+x 2) := by
  have hz : x=0 ↔ x 0=0 ∧ x 1=0 ∧ x 2=0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨a,b,c⟩; funext i; fin_cases i <;> assumption
  rcases bitCases (x 0) with a|a <;> rcases bitCases (x 1) with b|b <;>
    rcases bitCases (x 2) with c|c <;> simp [delta,hz,a,b,c,CharTwo.add_self_eq_zero]

set_option maxHeartbeats 1200000 in
/-- The linear equivalence and constant are recorded separately, so periods
    in the normalized coordinates return by the linear part alone. -/
theorem normal_form {f : Word 8→F} (hd : degreeLE 3 f) (hp : 0<mass f) (hw : mass f<64) :
    ∃ (e : (X×Y) ≃ₗ[F] Word 8) (o : Word 8) (q : Fin 3→Y→F) (b : Y→F),
      (∀ i, degreeLE 2 (q i)) ∧ degreeLE 3 b ∧ ∀ z, f (e z+o)=model q b z := by
  obtain ⟨idx,L,Q,b0,dl,dq,db,form⟩ := raw_exists hd hp hw
  let a (i : Fin 3) (y : Y) := L i y+1
  let k : X := fun i => a i 0
  let D := slope L dl
  let e := (shear D).trans (chart idx)
  let o := chart idx (k,0)
  have shifted (x : X) (y : Y) : e (x,y)+o=chart idx (x+(fun i => a i y),y) := by
    change chart idx (x+D y,y) + chart idx (k,0) = _
    rw [← map_add]; congr 1
    apply Prod.ext
    · funext i; change x i+(L i y-L i 0)+(L i 0+1)=x i+(L i y+1); ring
    · simp
  let cross (i j l : Fin 3) (y : Y) : F :=
    a j y*a l y + a l y*L j y + a j y*L l y + Q i y+1
  let q : Fin 3→Y→F := ![cross 0 1 2,cross 1 0 2,cross 2 0 1]
  let b (y : Y) := f (e (0,y)+o)+1
  have da (i : Fin 3) : degreeLE 1 (a i) := addDeg 1 (dl i) (constDeg 1 1)
  have dc (i j l : Fin 3) : degreeLE 2 (cross i j l) :=
    addDeg 2 (addDeg 2 (addDeg 2 (addDeg 2 (mulDeg 1 1 (da j) (da l))
      (mulDeg 1 1 (da l) (dl j))) (mulDeg 1 1 (da j) (dl l))) (dq i)) (constDeg _ 1)
  refine ⟨e,o,q,b,?_,?_,?_⟩
  · intro i; fin_cases i <;> exact dc _ _ _
  · let m := e.toLinearMap.comp (LinearMap.inr F X Y)
    have tr : degreeLE 3 (fun v => f (v+o)) := translateDeg 3 o hd
    have bd := degree_comp (q:=fun v => f (v+o)) m.toAddMonoidHom 3 tr
    exact addDeg 3 (f:=fun y => f (e (0,y)+o)) (g:=fun _ => 1) bd (constDeg (G:=Y) 3 1)
  · rintro ⟨x,y⟩
    rw [shifted,form]
    unfold model
    change _=delta x+dot x (fun i => q i y)+(f (e (0,y)+o)+1)
    rw [shifted,form,delta_poly]
    simp [dot,Fin.sum_univ_succ,raw,q,cross,a,Pi.add_apply] <;> ring_nf <;>
      simp only [show (2:F)=0 by decide,show (3:F)=1 by decide,show (4:F)=0 by decide,mul_zero,mul_one,add_zero,zero_add]

theorem normal_mass {f : Word 8→F} {g : X×Y→F} (e : (X×Y) ≃ₗ[F] Word 8) (o : Word 8)
    (h : ∀ z, f (e z+o)=g z) : mass f=mass g := by
  have mm := mass_equiv (e.toEquiv.trans (Equiv.addRight o)) f (f:=g) (fun z => (h z).symm)
  exact mm.symm

theorem normal_period {f : Word 8→F} {g : X×Y→F} (e : (X×Y) ≃ₗ[F] Word 8) (o : Word 8)
    (h : ∀ z, f (e z+o)=g z) {s} (hg : HasPeriods g s) : HasPeriods f s := by
  obtain ⟨L,inj,per⟩ := hg
  refine ⟨e.toLinearMap.comp L,e.injective.comp inj,?_⟩
  intro x v
  obtain ⟨z,hz⟩ := e.surjective (x-o)
  have eq : e z+o=x := by rw [hz,sub_add_cancel]
  rw [←eq]
  change f (e z+o+e (L v))=f (e z+o)
  rw [add_right_comm,← map_add,h,h,per]

end Binary60.Low
