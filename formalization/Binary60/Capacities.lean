import Binary60.Quotient
namespace Binary60
namespace Quotient
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

def threes (T : Word 4 → ℤ) : ℤ := ∑ x, if T x=3 then (1:ℤ) else 0

private theorem even_cap : ∀ u v : Fin 5, (u.val+v.val)%2=0 → u.val+v.val≤6 →
    let s : ℤ := u.val+v.val
    8*((if (u.val:ℤ)=3 then 1 else 0)+(if (v.val:ℤ)=3 then 1 else 0)) ≤ s^2-2*s := by decide

private theorem odd_cap : ∀ u v : Fin 5, (u.val+v.val)%2=1 → u.val+v.val≤5 →
    let s : ℤ := u.val+v.val
    8*((if (u.val:ℤ)=3 then 1 else 0)+(if (v.val:ℤ)=3 then 1 else 0)) ≤ -s^2+8*s-7 := by decide

theorem quotient_capacities (T : Word 4 → ℤ) (bounds : ∀ x,0≤T x ∧ T x≤4)
    (K : Finset (Word 3)) (nz : 0∉K) (small : K.card≤4)
    (h0 : walsh (pairSum T) 0=18)
    (spec : ∀ a, a≠0 → walsh (pairSum T) a=2-8*(if a∈K then 1 else 0)) :
    (K.card=0 → threes T≤1) ∧ (K.card=2 → threes T≤2) ∧
    (K.card=3 → threes T≤4) ∧ (K.card=4 → threes T≤3 ∧ pairSum T 0=0) := by
  let Q := pairSum T
  let q3 := fun x : Word 3 => (if T (Fin.cons 0 x)=3 then (1:ℤ) else 0)+
      (if T (Fin.cons 1 x)=3 then 1 else 0)
  have n3 : threes T=∑ x,q3 x := sum_cons _
  have E := energy Q K nz h0 spec
  have sum : (∑ x,Q x)=18 := (FourBits.walsh_zero Q).symm.trans h0
  have inv := invert_three Q K nz 18 h0 spec
  have origin : Q 0=4-(K.card:ℤ) := by
    have eq := inv 0
    simp [dot,sign] at eq; omega
  have qp (x : Word 3) : Q x≤6 ∧ (Q x)%2=(K.card:ℤ)%2 := by
    by_cases h : x=0
    · rw [h,origin]; omega
    have h' := inv x; rw [if_neg h] at h'
    have s := bounded_signed_sum K x; omega
  have weights (x : Word 3) : ∃ u v:Fin 5,
      (u.val:ℤ)=T (Fin.cons 0 x) ∧ (v.val:ℤ)=T (Fin.cons 1 x) := by
    have lo := bounds (Fin.cons 0 x); have hi := bounds (Fin.cons 1 x)
    exact ⟨⟨(T (Fin.cons 0 x)).toNat,by omega⟩,⟨(T (Fin.cons 1 x)).toNat,by omega⟩,Int.toNat_of_nonneg lo.1,Int.toNat_of_nonneg hi.1⟩
  have even (nn : (K.card:ℤ)%2=0) : 8*threes T≤8+4*(K.card:ℤ) := by
    have each (x : Word 3) : 8*q3 x≤(Q x)^2-2*Q x := by
      obtain ⟨u,v,a,b⟩ := weights x
      have q : Q x=(u.val:ℤ)+v.val := (congrArg₂ (·+·) a b).symm
      have h := qp x; rw [q] at h
      have cap := even_cap u v (by omega) (by omega)
      rw [q]; dsimp only [q3]; rw [←a,←b]
      exact cap
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => each x)
    rw [←Finset.mul_sum,←n3,Finset.sum_sub_distrib,←Finset.mul_sum,E,sum] at s
    omega
  have oddCase (nn : K.card=3) : threes T≤4 := by
    have each (x : Word 3) : 8*q3 x≤ -(Q x)^2+8*Q x-7 := by
      obtain ⟨u,v,a,b⟩ := weights x
      have q : Q x=(u.val:ℤ)+v.val := (congrArg₂ (·+·) a b).symm
      have h := qp x; rw [q,nn] at h
      have cap := odd_cap u v (by omega) (by omega)
      rw [q]; dsimp only [q3]; rw [←a,←b]
      exact cap
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => each x)
    rw [←Finset.mul_sum,←n3,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      ←Finset.mul_sum,E,sum,nn] at s
    simp only [Finset.sum_const,Finset.card_univ,card_word,nsmul_eq_mul] at s; omega
  exact ⟨fun h => by have := even (by rw [h]; decide); omega,
    fun h => by have := even (by rw [h]; decide); omega,oddCase,
    fun h => ⟨by have := even (by rw [h]; decide); omega,by change Q 0=0; omega⟩⟩
end Quotient
end Binary60
