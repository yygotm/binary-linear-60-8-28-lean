import Binary60.FiberRows
import Binary60.Census
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem walsh_two_points (ξ : Word 3) :
    let f := fun x:Word 4 => if Fin.tail x=0 then (1:ℤ) else 0
    walsh f (Fin.cons 0 ξ)=2 ∧ walsh f (Fin.cons 1 ξ)=0 := by
  let f := fun x:Word 4 => if Fin.tail x=0 then (1:ℤ) else 0
  have pair := Quotient.transform_pair f ξ
  have s (x:Word 3) : Quotient.pairSum f x=if x=0 then 2 else 0 := by
    change (if x=0 then 1 else 0)+(if x=0 then 1 else 0)=(if x=0 then (2:ℤ) else 0)
    split <;> decide
  have d (x:Word 3) : Quotient.pairDiff f x=0 := sub_self _
  dsimp only; change walsh f _=2 ∧ walsh f _=0
  rw [←pair.1,←pair.2]
  simp [walsh,s,d,ite_mul,dot,sign]

theorem walsh_add_delta {k} (g : Word k → ℤ) (z : Word k) :
    walsh (fun u => g u+deltaZero u) z=walsh g z+1 := by
  rw [←walsh_delta z]; unfold walsh; simp only [add_mul,Finset.sum_add_distrib]

private theorem cubic_binary_diff (a b : F) : a-b=a+b := by revert a b; decide

namespace Frame

theorem three_parity {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 3)
    (four : ∀ x:C, 4∣hammingNorm x.val)
    (e : Word 4 ≃ₗ[F] fr.kernelCode) (Y : Word 3 →ₗ[F] C)
    (zer : ∀ x, sliceT (fr.encoder e) 0 x=(if x=0 then -7 else 0)+(if x=Fin.cons 1 (0:Word 3) then 1 else 0))
    (units : ∀ (i:Fin 3) (x:Word 4), fr.slice e Y (Pi.single i 1) x=if Fin.tail x=0 then 1 else 0)
    (z : Word 3) : ∃ l b,∀ x,(fr.slice e Y z x:F)=Scalar.parity l b x := by
  let E := (fr.embed.comp e.toLinearMap).coprod Y
  let q := fun w : Word 4 × Word 3 => cubic (E w).val
  have deg : degreeLE 3 q := degree_comp (q:=fun y:C => cubic y.val) E.toAddMonoidHom 3 (cubic_degree four)
  have ct (x:Word 4) (z:Word 3) : q (x,z)=(fr.slice e Y z x:F) := by
    have eq : E (x,z)=Y z+fr.embed (e x) := add_comm _ _
    dsimp only [q]; rw [eq,fr.slice_eq]; exact cubic_excess_parity (four _)
  have zq (x : Word 4) : q (x,0)=Scalar.hbase x := by
    rw [ct]
    change ((sliceT (fr.encoder e) (Y 0).val x):F)=_
    rw [map_zero]; change ((sliceT (fr.encoder e) 0 x):F)=_
    rw [zer]; exact (by decide : ∀ x:Word 4,
      (((if x=0 then (-7:ℤ) else 0)+(if x=Fin.cons 1 (0:Word 3) then 1 else 0):ℤ):F)=Scalar.hbase x) x
  have same (i : Fin 3) (x : Word 4) : q (x,Pi.single i 1)=q (x,0) := by
    rw [ct,units,zq]; unfold Scalar.hbase; split <;> decide
  obtain ⟨l,hl⟩ := slice_affine q deg same z
  refine ⟨l,q (0,z)-q (0,0),fun x => ?_⟩
  have v := hl x
  rw [←ct]; unfold Scalar.parity
  rw [←zq]; linear_combination v

theorem three_spectra {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 3)
    (four : ∀ x:C, 4∣hammingNorm x.val) (e : Word 4 ≃ₗ[F] fr.kernelCode)
    (Y : Word 3 →ₗ[F] C)
    (inner : ∀ a:Word 3, a≠0 → mult (fr.encoder e) (Fin.cons 0 a)=3)
    (outer : ∀ a:Word 3, mult (fr.encoder e) (Fin.cons 1 a)=4)
    (units : ∀ (i:Fin 3) (x:Word 4), fr.slice e Y (Pi.single i 1) x=if Fin.tail x=0 then 1 else 0) :
    ∃ K : Word 3 → Finset (Word 3),
      (∀ z,Scalar.Spectrum (fr.slice e Y z) (K z)) ∧
      Scalar.Covers (Finset.univ.erase 0) (fun i => K (ThreeBits.pair i)) (K ThreeBits.triple) ∧
      Scalar.Covers Finset.univ (fun i => Scalar.exterior (fr.slice e Y (ThreeBits.pair i)))
        (Scalar.exterior (fr.slice e Y ThreeBits.triple)) := by
  let T := fr.slice e Y
  let H := rowHist (fr.encoder e) (C.subtype.comp Y)
  let I := fun (a u : Word 3) => H (Fin.cons 0 a) u+deltaZero u
  let O := fun (a : Word 3) => H (Fin.cons 1 a)
  have nn (a u) : 0≤H a u := by dsimp [H,rowHist]; positivity
  have ip (a u) : 0≤I a u := add_nonneg (nn _ _) (by unfold deltaZero; split <;> decide)
  have io (a) : 0<I a 0 := by have h := nn (Fin.cons 0 a) 0; simpa [I,deltaZero] using (show 0<H (Fin.cons 0 a) 0+1 by omega)
  have im (a : Word 3) (ha : a≠0) : (∑ u,I a u)=4 := by
    dsimp only [I]; rw [Finset.sum_add_distrib,show (∑ u,H (Fin.cons 0 a) u)=(mult (fr.encoder e) (Fin.cons 0 a):ℤ) from hist_mass _ _ _,inner a ha]
    simp [deltaZero]
  have om (a : Word 3) : (∑ u,O a u)=4 := by dsimp only [O,H]; rw [hist_mass,outer]; decide
  have wi (a z:Word 3) (ha:a≠0) : walsh (T z) (Fin.cons 0 a)=2-2*walsh (I a) z := by
    have e' := fr.walsh_slice four e Y z (Fin.cons 0 a) (cons_ne (Or.inr ha))
    have w := walsh_add_delta (H (Fin.cons 0 a)) z
    change walsh (I a) z=walsh (H (Fin.cons 0 a)) z+1 at w
    change 8*walsh (T z) (Fin.cons 0 a)= -(2^4)*walsh (H (Fin.cons 0 a)) z at e'
    omega
  have wo (a z:Word 3) : walsh (T z) (Fin.cons 1 a)= -2*walsh (O a) z := by
    have e' := fr.walsh_slice four e Y z (Fin.cons 1 a) (cons_ne (Or.inl (by decide)))
    change 8*walsh (T z) (Fin.cons 1 a)= -(2^4)*walsh (O a) z at e'; omega
  have ueq (i : Fin 3) : T (ThreeBits.unit i)=(fun x:Word 4 => if Fin.tail x=0 then (1:ℤ) else 0) := funext (units i)
  have ci (a) (ha:a≠0) := ThreeBits.four_row_spectra (ip a) (im a ha) (by
    intro i; have h := wi a (ThreeBits.unit i) ha; rw [ueq,(walsh_two_points a).1] at h; omega)
  have co (a) := ThreeBits.four_row_spectra (f:=O a) (nn _) (om a) (by
    intro i; have h := wo a (ThreeBits.unit i); rw [ueq,(walsh_two_points a).2] at h; omega)
  let K := fun z : Word 3 => Finset.univ.filter (fun a:Word 3 => a≠0 ∧ walsh (I a) z≠0)
  refine ⟨K,?_,?_,?_⟩
  · intro z
    refine ⟨by simp [K],?_,?_⟩
    · intro a ha
      have nw := ThreeBits.positive_extreme (ip a) (im a ha) (io a) z
      rw [wi _ _ ha]
      rcases (ci a ha).1 z with v|v|v <;> simp [K,ha,v] at *
    · intro a
      rw [wo]; rcases (co a).1 z with v|v|v <;> rw [v] <;> decide
  · have sub (z) : K z⊆Finset.univ.erase 0 := by intro a ha; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2.1,Finset.mem_univ _⟩
    refine ⟨fun _ => sub _,sub _,?_⟩
    intro a ha
    have nz := (Finset.mem_erase.mp ha).1
    have act (z) : (if a∈K z then (1:ℤ) else 0)=ThreeBits.active (I a) z := by
      by_cases h : walsh (I a) z=0 <;> simp [K,nz,ThreeBits.active,h]
    dsimp only; simp_rw [act]
    have tr : a∈K ThreeBits.triple ↔ walsh (I a) ThreeBits.triple≠0 := by simp [K,nz]
    rw [tr]
    have rel := (ci a nz).2
    by_cases h : walsh (I a) ThreeBits.triple=0 <;> simpa [ThreeBits.active,h] using rel
  · refine ⟨fun _ => Finset.subset_univ _,Finset.subset_univ _,?_⟩
    intro a _
    have eq (z) : a∈Scalar.exterior (T z) ↔ walsh (O a) z≠0 := by simp [Scalar.exterior,wo]
    have act (z) : (if a∈Scalar.exterior (T z) then (1:ℤ) else 0)=ThreeBits.active (O a) z := by
      simp only [if_congr (eq z) rfl rfl]; by_cases h : walsh (O a) z=0 <;> simp [h,ThreeBits.active]
    change (let n := ∑ i:Fin 3, if a∈Scalar.exterior (T (ThreeBits.pair i)) then (1:ℤ) else 0; (n=0 ∧ a∈Scalar.exterior (T ThreeBits.triple)) ∨ (n=1 ∧ a∉Scalar.exterior (T ThreeBits.triple)) ∨ (n=3 ∧ a∉Scalar.exterior (T ThreeBits.triple)))
    dsimp only; simp_rw [act]; rw [eq]
    have rel := (co a).2
    by_cases h : walsh (O a) ThreeBits.triple=0 <;> simpa [ThreeBits.active,h] using rel
end Frame
end Binary60
