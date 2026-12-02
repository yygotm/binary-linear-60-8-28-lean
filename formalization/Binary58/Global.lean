import Binary58.Characters
import Binary58.Spectrum

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

def excess {n : ℕ} (x : Word n) : ℤ := ((hammingNorm x:ℤ)-28)/4

theorem excess_zero (n : ℕ) : excess (0 : Word n) = -7 := by norm_num [excess]

theorem weight_eq {n : ℕ} {x : Word n} (h : 4 ∣ hammingNorm x) :
    (hammingNorm x:ℤ) = 28 + 4 * excess x := by unfold excess; omega

theorem centered {α : Type*} (s : Finset α) (v T : α → ℤ) (b : ℤ)
    (hv : ∀ x, v x = 2-b*T x) :
    (∑ x ∈ s, v x) = 2*s.card - b * ∑ x ∈ s, T x ∧
    (∑ x ∈ s, (v x)^2) = 4*s.card - (4*b) * (∑ x ∈ s, T x) + b^2 * ∑ x ∈ s, (T x)^2 ∧
    (∑ x ∈ s, (v x)^3) = 8*s.card - (12*b) * (∑ x ∈ s, T x) +
      (6*b^2) * (∑ x ∈ s, (T x)^2) - b^3 * ∑ x ∈ s, (T x)^3 := by
  have h2 (x) : (v x)^2 = 4-(4*b)*T x+b^2*(T x)^2 := by rw [hv]; ring
  have h3 (x) : (v x)^3 = 8-(12*b)*T x+(6*b^2)*(T x)^2-b^3*(T x)^3 := by rw [hv]; ring
  constructor
  · simp_rw [hv]; simp [Finset.sum_sub_distrib,← Finset.mul_sum,mul_comm]
  constructor
  · simp_rw [h2]; simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]; ring
  · simp_rw [h3]; simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]; ring

theorem global_raw {C : BinaryCode 58} (hk : rank C=7) (hf : full C)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) :
    (∑ x : C, excess x.val) = 32 ∧
    (∑ x : C, (excess x.val)^2) = 124+4*dup C Finset.univ ∧
    (∑ x : C, (excess x.val)^3) ≤ 89+3*dup C Finset.univ := by
  have hc : Fintype.card C = 128 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=7 from hk]; decide
  obtain ⟨h1,h2,h3⟩ := centered (α:=C) Finset.univ (fun x => signed Finset.univ x.val)
    (fun x => excess x.val) 8 (fun x => by rw [signed_univ,weight_eq (four x)]; norm_num; ring)
  rw [signed_first hf] at h1
  rw [signed_second,hk] at h2
  have bound := signed_third_nonneg C Finset.univ
  rw [h3] at bound
  simp only [Finset.card_univ,Fintype.card_fin,hc,Nat.cast_ofNat] at h1 h2 bound
  norm_num1 at h1 h2 bound
  omega

private theorem int_gap (u : ℤ) : 0≤u^2-u := by
  by_cases hu : 1≤u
  · nlinarith [mul_nonneg (show 0≤u by omega) (show 0≤u-1 by omega)]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show u≤0 by omega) (show u-1≤0 by omega)]

theorem weights58 {C : BinaryCode 58} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 28)
    (hf : full C) (four : ∀ x : C, 4 ∣ hammingNorm x.val) (dle : dup C Finset.univ ≤ 1)
    (x : C) : hammingNorm x.val ∈ ({0,28,32,36,40,44,48} : Finset ℕ) := by
  by_cases hx : x=0
  · simp [hx]
  have lo := hd _ x.property (fun h => hx (Subtype.ext h))
  have hi := (weight_le_effective x).trans (effective_le C)
  have no52 : hammingNorm x.val ≠ 52 := by
    intro hw
    have h := (residual_bound (k:=6) hk hd x hx (by change hammingNorm x.val<56; omega)).trans (effective_le C)
    simp only [wt, hw] at h
    norm_num [g] at h
  have no56 : hammingNorm x.val ≠ 56 := by
    intro hw
    let f := fun y : C => (excess y.val)^2 - excess y.val
    have sub : (∑ y ∈ ({0,x} : Finset C), f y) ≤ ∑ y : C, f y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => int_gap _)
    have ex : excess x.val=7 := by norm_num [excess,hw]
    obtain ⟨m1,m2,_⟩ := global_raw hk hf four
    simp only [f,Finset.sum_sub_distrib] at sub
    rw [m1,m2] at sub
    norm_num [Ne.symm hx,ex,excess_zero] at sub
    omega
  have := four x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

noncomputable abbrev A {n : ℕ} (C : BinaryCode n) (i : ℕ) : ℤ := wordCount C (28+4*i)

theorem bins58 {C : BinaryCode 58} (hs : ∀ x : C,
    hammingNorm x.val ∈ ({0,28,32,36,40,44,48} : Finset ℕ)) (j : ℕ) :
    (∑ x : C, (excess x.val)^j) = (-7:ℤ)^j + 0^j*A C 0 + 1^j*A C 1 +
      2^j*A C 2 + 3^j*A C 3 + 4^j*A C 4 + 5^j*A C 5 := by
  let ws : Finset ℕ := {0,28,32,36,40,44,48}
  let f := fun w : ℕ => (((w:ℤ)-28)/4)^j
  have tab (v : ℕ→ℤ) : ∑ w ∈ ws, v w =
      v 0+v 28+v 32+v 36+v 40+v 44+v 48 := by simp [ws,add_assoc]
  change (∑ x : C, f (hammingNorm x.val)) = _
  rw [sum_on_weights C ws hs, tab]
  simp only [count_zero]
  dsimp [f,A]
  norm_num1 <;> simp only [mul_one]

noncomputable def halfLines (C : BinaryCode 58) : ℤ :=
  131 + dup C Finset.univ - 2*A C 2 - 8*A C 3 - 20*A C 4 - 40*A C 5

theorem shifted58 {C : BinaryCode 58} (hk : rank C=7) (hf : full C)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val)
    (hs : ∀ x : C, hammingNorm x.val ∈ ({0,28,32,36,40,44,48} : Finset ℕ)) :
    0≤halfLines C ∧
    A C 1+2*A C 2+3*A C 3+4*A C 4+5*A C 5=39 ∧
    A C 1+4*A C 2+9*A C 3+16*A C 4+25*A C 5=75+4*dup C Finset.univ ∧
    A C 1+8*A C 2+27*A C 3+64*A C 4+125*A C 5=432+3*dup C Finset.univ-3*halfLines C ∧
    (∑ x : C, (excess x.val)^3) = 89+3*dup C Finset.univ-3*halfLines C := by
  obtain ⟨m1,m2,m3⟩ := global_raw hk hf four
  have a := bins58 hs 1
  have b := bins58 hs 2
  have c := bins58 hs 3
  norm_num1 at a b c
  simp only [pow_one, zero_mul, one_mul, add_zero, zero_add] at a b c
  unfold halfLines
  omega
end Binary58
