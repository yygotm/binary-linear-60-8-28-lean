import Binary60.Quotient
import Binary60.AffineSlice
namespace Binary60
namespace Scalar
open BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192

def hbase (x : Word 4) : F := if Fin.tail x=0 then 1 else 0
def parity (l : Word 4) (b : F) (x : Word 4) : F := hbase x+dot x l+b

set_option maxRecDepth 32768 in
/-- Only the affine mask, its constant and the quotient character vary. -/
theorem parity_shapes : ∀ l : Word 4, ∀ b : F,
    let f := parity l b
    let o := mass f
    (o=2 ∨ o=6 ∨ o=8 ∨ o=10 ∨ o=14) ∧
    (o=2 ∨ o=10 → f (Fin.cons 0 (0:Word 3))=1 ∧ f (Fin.cons 1 (0:Word 3))=1) ∧
    (o=6 → ∀ a:Word 3, ∃ x:Word 3, x≠0 ∧ dot a x=0 ∧ f (Fin.cons 0 x)=1) := by decide

def number {k} (T : Word k → ℤ) (i : ℤ) : ℤ := ∑ x, if T x=i then 1 else 0

def oddCount {k} (T : Word k → ℤ) : ℤ := ∑ x,T x%2

theorem parity_measure {T : Word 4 → ℤ} {l : Word 4} {b : F}
    (par : ∀ x,(T x:F)=parity l b x) : oddCount T=(mass (parity l b):ℤ) := by
  unfold oddCount mass; rw [Nat.cast_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [←par]
  have val := ZMod.val_intCast (n:=2) (T x)
  omega

theorem small_moments {k} (T : Word k → ℤ) (bounds : ∀ x,0≤T x ∧ T x≤4) :
    (∑ x,T x^2)=2*(∑ x,T x)-oddCount T+4*number T 3+8*number T 4 ∧
    (∑ x,T x)=oddCount T+2*number T 2+2*number T 3+4*number T 4 ∧
    number T 3≤oddCount T ∧ number T 2+oddCount T+number T 4≤2^k ∧
    0≤number T 2 ∧ 0≤number T 3 ∧ 0≤number T 4 := by
  let a := fun i x => if T x=i then (1:ℤ) else 0
  have each (x) : T x^2=2*T x-T x%2+4*a 3 x+8*a 4 x ∧
      T x=T x%2+2*a 2 x+2*a 3 x+4*a 4 x ∧
      a 3 x≤T x%2 ∧ a 2 x+T x%2+a 4 x≤1 := by
    have bb := bounds x
    rcases (show T x=0 ∨ T x=1 ∨ T x=2 ∨ T x=3 ∨ T x=4 by omega) with h|h|h|h|h <;> rw [h] <;> norm_num [a,h]
  have nn (i) : 0≤number T i := Finset.sum_nonneg (fun x _ => by split <;> decide)
  obtain ⟨first,second,third,fourth⟩ := (show
      (∀ x,T x^2=2*T x-T x%2+4*a 3 x+8*a 4 x) ∧
      (∀ x,T x=T x%2+2*a 2 x+2*a 3 x+4*a 4 x) ∧
      (∀ x,a 3 x≤T x%2) ∧ (∀ x,a 2 x+T x%2+a 4 x≤1) from
      ⟨fun x => (each x).1,fun x => (each x).2.1,fun x => (each x).2.2.1,fun x => (each x).2.2.2⟩)
  have h1 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => first x)
  have h2 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => second x)
  have h3 := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => third x)
  have h4 := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => fourth x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Quotient.card_word,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat] at h1 h2 h4
  exact ⟨h1,h2,h3,h4,nn _,nn _,nn _⟩

noncomputable def exterior (T : Word 4 → ℤ) :=
  Finset.univ.filter (fun a:Word 3 => walsh T (Fin.cons 1 a)≠0)

structure Spectrum (T : Word 4 → ℤ) (K : Finset (Word 3)) where
  nz : 0∉K
  inner : ∀ a, a≠0 → walsh T (Fin.cons 0 a)=2-8*(if a∈K then 1 else 0)
  outer : ∀ a:Word 3, walsh T (Fin.cons 1 a)=0 ∨ walsh T (Fin.cons 1 a)=8 ∨ walsh T (Fin.cons 1 a)= -8

theorem energy16 (T : Word 4 → ℤ) (K : Finset (Word 3)) (s : Spectrum T K) (m : ℤ)
    (total : (∑ x,T x)=m) :
    16*(∑ x,T x^2)=m^2+28+32*(K.card:ℤ)+64*((exterior T).card:ℤ) := by
  have zero : walsh T (Fin.cons 0 (0:Word 3))=m := by
    rw [show (Fin.cons (0:F) (0:Word 3) : Word 4)=0 by decide,FourBits.walsh_zero,total]
  have inner (a:Word 3) : (walsh T (Fin.cons 0 a))^2=
      (if a=0 then m^2 else 4)+(if a∈K then 32 else 0) := by
    by_cases h : a=0
    · simp [h,zero,s.nz]
    rw [s.inner a h]; by_cases v : a∈K <;> simp [h,v]
  have out (a:Word 3) : (walsh T (Fin.cons 1 a))^2=if a∈exterior T then 64 else 0 := by
    rcases s.outer a with e|e|e <;> simp [exterior,e]
  have v := parseval T
  rw [Quotient.sum_cons (fun x => (walsh T x)^2)] at v
  simp_rw [inner,out] at v
  have zeroSum : (∑ a:Word 3,if a=0 then m^2 else (4:ℤ))=m^2+28 := by
    have p (a:Word 3) : (if a=0 then m^2 else 4)=4+(if a=0 then m^2-4 else 0) := by split <;> ring
    simp_rw [p]; rw [Finset.sum_add_distrib]; simp [Quotient.card_word,Word,Fintype.card_fun]; ring
  have count (S : Finset (Word 3)) (v : ℤ) : (∑ a:Word 3,if a∈S then v else 0)=(S.card:ℤ)*v := by
    rw [←Finset.sum_filter]; simp
  simp only [Finset.sum_add_distrib,zeroSum,count] at v
  linarith only [v]

theorem quotient_spectrum {T : Word 4 → ℤ} {K} (s : Spectrum T K) :
    ∀ a, a≠0 → walsh (Quotient.pairSum T) a=2-8*(if a∈K then 1 else 0) :=
  fun a ha => (Quotient.transform_pair T a).1.trans (s.inner a ha)

theorem quotient_total (T : Word 4 → ℤ) : walsh (Quotient.pairSum T) 0=∑ x,T x :=
  (FourBits.walsh_zero _).trans (Quotient.sum_cons _).symm
end Scalar
end Binary60
