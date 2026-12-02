import Binary60.Spectrum
import Binary60.Divisibility
import Binary60.KT
namespace Binary60
open BinaryBasics CodeArithmetic Binary58
open scoped BigOperators Classical

def support60 (C : BinaryCode 60) : Prop :=
  ∀ x : C, hammingNorm x.val ∈ ({0,28,32,36,40,44} : Finset ℕ)

theorem support_of_four {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) : support60 C := by
  intro x
  by_cases h : x=0
  · simp [h]
  have h₁ := excess_bounds hk hd four x h
  have h₂ := weight_eq (four x)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem bins {C : BinaryCode 60} (hs : ∀ x : C,
    hammingNorm x.val ∈ ({0,28,32,36,40,44} : Finset ℕ)) (j : ℕ) :
    (∑ x : C, (excess x.val)^j) = (-7:ℤ)^j + 0^j*A C 0 + 1^j*A C 1 +
      2^j*A C 2 + 3^j*A C 3 + 4^j*A C 4 := by
  let ws : Finset ℕ := {0,28,32,36,40,44}
  let f := fun w : ℕ => (((w:ℤ)-28)/4)^j
  have tab (v : ℕ→ℤ) : ∑ w ∈ ws, v w =
      v 0+v 28+v 32+v 36+v 40+v 44 := by simp [ws,add_assoc]
  change (∑ x : C, f (hammingNorm x.val)) = _
  rw [sum_on_weights C ws hs, tab]
  simp only [count_zero]
  dsimp [f,A]
  norm_num1 <;> simp only [mul_one]


theorem distribution {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) :
    A C 0=180-A C 3-3*A C 4 ∧ A C 1=15+3*A C 3+8*A C 4 ∧
    A C 2=60-3*A C 3-6*A C 4 ∧ lines C Finset.univ=80-2*A C 3-8*A C 4 := by
  have proj := projective hk hd
  obtain ⟨m₁,m₂,m₃⟩ := global hk proj.1 proj.2 four
  have hs := support_of_four hk hd four
  have a := bins hs 0
  have b := bins hs 1
  have c := bins hs 2
  have d := bins hs 3
  have sz : Fintype.card C=256 := by rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=8 from hk]; decide
  simp only [pow_zero,one_mul,Finset.sum_const,Finset.card_univ,sz,nsmul_eq_mul,mul_one] at a
  norm_num1 at a b c d
  simp only [pow_one,one_mul,zero_mul,zero_add,add_zero] at b c d
  omega

def cubic {n : ℕ} (x : Word n) : F := 1+((hammingNorm x/4 : ℕ):F)

theorem cubic_degree {n : ℕ} {C : BinaryCode n} (four : ∀ x : C, 4 ∣ hammingNorm x.val) :
    degreeLE 3 (fun x : C => cubic x.val) := by
  intro a b c d x
  have h := quarterWeight_degree C four a b c d x
  simp only [diff,cubic] at *
  linear_combination h

theorem cubic_mass {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) :
    (mass (fun x : C => cubic x.val):ℤ)=16+4*A C 3+8*A C 4 := by
  have hs := support_of_four hk hd four
  let f := fun w : ℕ => (((1:F)+(w/4:ℕ)).val:ℤ)
  have hu := sum_on_weights C _ hs f
  simp only [mass,Nat.cast_sum]
  change (∑ x : C, f (hammingNorm x.val)) = _
  have eq : (∑ x : C, f (hammingNorm x.val)) = 1+A C 1+A C 3 := by
      rw [hu]
      have tab (g : ℕ → ℤ) : (∑ w ∈ ({0,28,32,36,40,44} : Finset ℕ),g w)=
          g 0+g 28+g 32+g 36+g 40+g 44 := by simp [add_assoc]
      rw [tab]
      simp only [show f 0=1 by decide,show f 28=0 by decide,show f 32=1 by decide,
        show f 36=0 by decide,show f 40=1 by decide,show f 44=0 by decide,count_zero,
        Nat.cast_one,zero_mul,one_mul,add_zero]
  rw [eq,(distribution hk hd four).2.1]; ring
end Binary60
