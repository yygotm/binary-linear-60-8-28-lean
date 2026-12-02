import Binary60.Scalar
import Binary60.Capacities
namespace Binary60
namespace Scalar
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

private theorem nonzero_common : ∀ a b : Word 3, ∃ x:Word 3, x≠0 ∧ dot a x=0 ∧ dot b x=0 := by decide

theorem side_row {T : Word 4 → ℤ} {K : Finset (Word 3)} (s : Spectrum T K)
    (lo : ∀ x,0≤T x ∧ T x≤2) (m : (∑ x,T x)=10)
    {l : Word 4} {b:F} (par : ∀ x,(T x:F)=parity l b x) :
    ∃ i : Fin 4, CosetCounts.side i=((K.card:ℤ),((exterior T).card:ℤ)) := by
  let o := oddCount T
  let Q := Quotient.pairSum T
  have od : o=mass (parity l b) := parity_measure par
  obtain ⟨opts,at0,at6⟩ := parity_shapes l b
  have oset : o=2 ∨ o=6 ∨ o=8 ∨ o=10 ∨ o=14 := by omega
  have z (w : ℤ) (hi : 2<w) : number T w=0 :=
    Finset.sum_eq_zero (fun x _ => if_neg (by have := lo x; omega))
  have h3 := z 3 (by decide); have h4 := z 4 (by decide)
  have h := small_moments T (fun x => ⟨(lo x).1,(lo x).2.trans (by decide)⟩)
  have energy := energy16 T K s 10 m
  have rel : 2*(K.card:ℤ)+4*((exterior T).card:ℤ)=12-o := by dsimp only [o]; omega
  have inv := Quotient.invert_three Q K s.nz 10 ((quotient_total T).trans m) (quotient_spectrum s)
  have q0 : Q 0=3-(K.card:ℤ) := by have eq := inv 0; simp [dot,sign] at eq; omega
  have nn (x : Word 3) : 0≤Q x := add_nonneg (lo _).1 (lo _).1
  have no2 : K.card≠2 := by
    intro eq
    obtain ⟨a,c,ac,rfl⟩ := Finset.card_eq_two.mp eq
    obtain ⟨x,nx,a0,c0⟩ := nonzero_common a c
    have e := inv x; simp [nx,ac,a0,c0,sign] at e; have := nn x; omega
  have odd_pos (x) (eq : parity l b x=1) : 1≤T x := by
    by_contra! low
    have zero : T x=0 := by have := lo x; omega
    have e := (par x).trans eq; simp [zero] at e
  have cap₀ := nn 0
  have e0 (oh : o=2 ∨ o=10) : (K.card:ℤ)≤1 := by
    obtain ⟨a,c⟩ := at0 (by omega)
    have u := odd_pos _ a; have v := odd_pos _ c
    change T (Fin.cons 0 (0:Word 3))+T (Fin.cons 1 (0:Word 3))=3-(K.card:ℤ) at q0
    omega
  have e6 (oh : o=6) : K.card≠1 := by
    intro eq
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp eq
    obtain ⟨x,nx,dx,odd⟩ := at6 (by omega) a
    have einv := inv x
    rw [ha,Finset.sum_singleton,dx,if_neg nx] at einv
    have u := odd_pos _ odd; have v := (lo (Fin.cons 1 x)).1
    change 8*(T (Fin.cons 0 x)+T (Fin.cons 1 x))=_ at einv
    rw [show sign (0:F)=1 by decide] at einv; omega
  have plen : o≤10 := by dsimp only [o]; omega
  rcases oset with oo|oo|oo|oo|oo
  · refine ⟨0,?_⟩; change ((1:ℤ),2)=_
    have c := e0 (Or.inl oo); exact Prod.ext (by omega) (by omega)
  · refine ⟨1,?_⟩; change ((3:ℤ),0)=_
    have c := e6 oo; exact Prod.ext (by omega) (by omega)
  · refine ⟨2,?_⟩; change ((0:ℤ),1)=_
    exact Prod.ext (by omega) (by omega)
  · refine ⟨3,?_⟩; change ((1:ℤ),0)=_
    exact Prod.ext (by omega) (by omega)
  · omega

theorem high_row {T : Word 4 → ℤ} {K : Finset (Word 3)} (s : Spectrum T K)
    (bounds : ∀ x,0≤T x ∧ T x≤4) (m : (∑ x,T x)=18)
    {l : Word 4} {b:F} (par : ∀ x,(T x:F)=parity l b x)
    (cap4 : number T 4=0 ∨ number T 4=1)
    (cs : (7-(K.card:ℤ),((exterior T).card:ℤ)) ∈ CosetCounts.spectra)
    (h3 : 3≤number T 3) : number T 3=3 ∧ number T 4=1 := by
  have odd := parity_measure par
  obtain ⟨opts,at0,_⟩ := parity_shapes l b
  have oset : oddCount T=2 ∨ oddCount T=6 ∨ oddCount T=8 ∨ oddCount T=10 ∨ oddCount T=14 := by omega
  have h := small_moments T bounds
  have en := energy16 T K s 18 m
  have ss := CosetCounts.table_covered cs oset ⟨h3,h.2.2.1⟩ cap4
    (n₂:=number T 2) (by omega) (by omega) (by omega)
  let Q := Quotient.pairSum T
  have q0 := Quotient.invert_three Q K s.nz 18 ((quotient_total _).trans m) (quotient_spectrum s) 0
  simp [dot,sign] at q0
  have nn : 0≤Q 0 := add_nonneg (bounds _).1 (bounds _).1
  have c := Quotient.quotient_capacities T bounds K s.nz (by omega) ((quotient_total _).trans m) (quotient_spectrum s)
  have fail (eq : K.card=4) : oddCount T≠10 := by
    intro oh
    obtain ⟨a,b'⟩ := at0 (Or.inr (by omega))
    have e := (c.2.2.2 eq).2
    change T (Fin.cons 0 (0:Word 3))+T (Fin.cons 1 (0:Word 3))=0 at e
    have v := (bounds (Fin.cons 1 (0:Word 3))).1
    have u := (bounds (Fin.cons 0 (0:Word 3))).1
    have zero : T (Fin.cons 0 (0:Word 3))=0 := by omega
    have bad := (par _).trans a; simp [zero] at bad
  have id : number T 3=Quotient.threes T := rfl
  apply CosetCounts.survivors _ ss
  · dsimp only; intro e; rw [id]; exact c.1 (by omega)
  · dsimp only; intro e; rw [id]; exact c.2.1 (by omega)
  · dsimp only; intro e; rw [id]; exact c.2.2.1 (by omega)
  · dsimp only; intro e; rw [id]; exact ⟨(c.2.2.2 (by omega)).1,fail (by omega)⟩
end Scalar
end Binary60
