import Binary60.FourBits
import Binary60.CosetCounts
namespace Binary60
namespace Quotient
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem sum_bits {A : Type*} [AddCommMonoid A] (f : F → A) : (∑ b,f b)=f 0+f 1 :=
  Fin.sum_univ_two f

theorem sum_cons {k} {A : Type*} [AddCommMonoid A] (f : Word (k+1) → A) :
    (∑ x,f x)=∑ y:Word k,(f (Fin.cons 0 y)+f (Fin.cons 1 y)) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => F)
  have eq := e.sum_comp f
  rw [←eq,Fintype.sum_prod_type,sum_bits,Finset.sum_add_distrib]
  rfl

theorem dot_cons {k} (a b:F) (x y:Word k) :
    dot (Fin.cons a x) (Fin.cons b y)=a*b+dot x y := by rw [dot,Fin.sum_univ_succ]; rfl

def pairSum {k} (T : Word (k+1) → ℤ) (x : Word k) :=
  T (Fin.cons 0 x)+T (Fin.cons 1 x)

def pairDiff {k} (T : Word (k+1) → ℤ) (x : Word k) :=
  T (Fin.cons 0 x)-T (Fin.cons 1 x)

theorem transform_pair {k} (T : Word (k+1) → ℤ) (ξ : Word k) :
    walsh (pairSum T) ξ=walsh T (Fin.cons 0 ξ) ∧ walsh (pairDiff T) ξ=walsh T (Fin.cons 1 ξ) := by
  constructor <;> unfold walsh <;> rw [sum_cons (fun x => T x*_)] <;>
    apply Finset.sum_congr rfl <;> intro x _ <;>
    simp only [pairSum,pairDiff,dot_cons,zero_mul,one_mul,zero_add,sign_add,show sign 0=1 by decide,
      show sign 1= -1 by decide,one_mul,neg_one_mul] <;> ring

theorem card_word (k : ℕ) : Fintype.card (Word k)=2^k := by simp [Word,Fintype.card_fun]

theorem sum_nonzero_sign {k} (x : Word k) :
    (∑ a ∈ Finset.univ.erase (0:Word k),sign (dot a x))=
      (if x=0 then (2:ℤ)^k else 0)-1 := by
  have h := Finset.sum_erase_add (s:=Finset.univ) (fun a => sign (dot a x)) (Finset.mem_univ 0)
  rw [char_orthogonal] at h
  have z : sign (dot 0 x)=1 := by simp [sign,dot]
  rw [z] at h; omega

/-- Invert the seven nontrivial coefficients 2 or -6 on the quotient. -/
theorem invert_three (Q : Word 3 → ℤ) (K : Finset (Word 3)) (nz : 0∉K) (z : ℤ)
    (h0 : walsh Q 0=z) (spec : ∀ a, a≠0 → walsh Q a=2-8*(if a∈K then 1 else 0)) (x : Word 3) :
    8*Q x=z+2*((if x=0 then 8 else 0)-1)-8*(∑ a ∈ K,sign (dot a x)) := by
  let f := fun a : Word 3 => walsh Q a*sign (dot a x)
  have h := walsh_inversion Q x
  change (∑ a,walsh Q a*sign (dot x a))=8*Q x at h
  simp_rw [dot_comm x _] at h
  change (∑ a,f a)=8*Q x at h
  have eq := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ 0)
  rw [h] at eq
  have zero : f 0=z := by simp [f,h0,dot,sign]
  rw [zero] at eq
  let s := Finset.univ.erase (0:Word 3)
  have one (a : Word 3) (ha : a∈s) : f a=2*sign (dot a x)-8*(if a∈K then sign (dot a x) else 0) := by
    rw [show f a=walsh Q a*sign (dot a x) from rfl,spec a (Finset.mem_erase.mp ha).1]
    split_ifs <;> ring
  have sum := Finset.sum_congr rfl one
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_filter] at sum
  have keep : s.filter (fun a => a∈K)=K := by ext a; by_cases h : a=0 <;> simp [s,h,nz]
  rw [keep] at sum
  change (∑ a∈s,f a)+z=8*Q x at eq
  rw [sum,sum_nonzero_sign] at eq
  norm_num1 at eq
  linarith only [eq]

theorem bounded_signed_sum {k} (K : Finset (Word k)) (x : Word k) :
    -(K.card:ℤ)≤(∑ a∈K,sign (dot a x)) ∧
    (∑ a∈K,sign (dot a x))≤(K.card:ℤ) ∧
    (∑ a∈K,sign (dot a x))%2=(K.card:ℤ)%2 := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.sum_insert h,Finset.card_insert_of_notMem h,Nat.cast_add_one]
    rcases FourBits.sign_cases (dot a x) with e|e <;> rw [e] <;> omega

theorem energy (Q : Word 3 → ℤ) (K : Finset (Word 3)) (nz : 0∉K)
    (h0 : walsh Q 0=18) (spec : ∀ a, a≠0 → walsh Q a=2-8*(if a∈K then 1 else 0)) :
    (∑ x,(Q x)^2)=44+4*(K.card:ℤ) := by
  have pt (a:Word 3) : (walsh Q a)^2=4+(if a=0 then 320 else 0)+(if a∈K then 32 else 0) := by
    by_cases h : a=0
    · subst a; simp [h0,nz]
    rw [spec a h]; by_cases e : a∈K <;> simp [h,e]
  have eq := parseval Q
  simp_rw [pt] at eq
  have sub : Finset.univ.filter (fun a => a∈K)=K := by ext; simp
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,←Finset.sum_filter,
    sub,Finset.sum_const,Finset.card_univ,card_word,nsmul_eq_mul] at eq
  omega
end Quotient
end Binary60
