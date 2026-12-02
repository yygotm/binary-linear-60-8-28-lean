import Binary58.Geometry

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

noncomputable def dupSet {n : ℕ} (C : BinaryCode n) (s : Finset (Fin n)) :=
  (s ×ˢ s).filter (fun ij => ij.1 < ij.2 ∧ column C ij.1 = column C ij.2)

noncomputable def dup {n : ℕ} (C : BinaryCode n) (s : Finset (Fin n)) : ℤ :=
  (dupSet C s).card

theorem dup_nonneg {n : ℕ} (C : BinaryCode n) (s : Finset (Fin n)) : 0 ≤ dup C s := by
  unfold dup; positivity

theorem dup_mono {n : ℕ} (C : BinaryCode n) {s t : Finset (Fin n)} (h : s ⊆ t) :
    dup C s ≤ dup C t := by
  unfold dup
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product h h))

def signed {n : ℕ} (s : Finset (Fin n)) (x : Word n) : ℤ := ∑ i ∈ s, sign (x i)

private theorem mean {n : ℕ} {C : BinaryCode n} (l : C →+ F) :
    ∑ x : C, sign (l x) = (if l=0 then (2:ℤ)^(rank C) else 0) := by
  rw [char_sum, Module.card_eq_pow_finrank (K:=F)]
  simp [rank]

theorem signed_first {n : ℕ} {C : BinaryCode n} (hf : full C) (s : Finset (Fin n)) :
    ∑ x : C, signed s x.val = 0 := by
  unfold signed
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  exact (mean (column C i)).trans (if_neg (hf i))

private theorem add_zero_iff (a b : F) : a+b=0 ↔ a=b := by revert a b; decide

private theorem mean_two {n : ℕ} (C : BinaryCode n) (i j : Fin n) :
    (∑ x : C, sign (x.val i)*sign (x.val j)) =
      (if column C i = column C j then (2:ℤ)^rank C else 0) := by
  simp_rw [← sign_add]
  have eq : column C i + column C j = 0 ↔ column C i = column C j := by
    exact ⟨fun h => AddMonoidHom.ext (fun x => (add_zero_iff _ _).mp (DFunLike.congr_fun h x)),
      fun h => AddMonoidHom.ext (fun x => (add_zero_iff _ _).mpr (DFunLike.congr_fun h x))⟩
  have h := mean (column C i + column C j)
  rw [if_congr eq rfl rfl] at h
  exact h

theorem signed_second {n : ℕ} (C : BinaryCode n) (s : Finset (Fin n)) :
    ∑ x : C, (signed s x.val)^2 = (2:ℤ)^rank C * (s.card+2*dup C s) := by
  let p := fun i j : Fin n => if i<j ∧ column C i=column C j then (1:ℤ) else 0
  have dp : ∑ i ∈ s, ∑ j ∈ s, p i j = dup C s := by
    simp only [dup,dupSet,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Finset.sum_product,p]
  have split (i j : Fin n) :
      (if column C i=column C j then (2:ℤ)^rank C else 0) =
        (2:ℤ)^rank C * ((if i=j then 1 else 0) + p i j + p j i) := by
    rcases lt_trichotomy i j with h|rfl|h
    · by_cases eq : column C i=column C j <;> simp [p,h,ne_of_lt h,not_lt.mpr h.le,eq]
    · simp [p]
    · by_cases eq : column C i=column C j <;> simp [p,h,ne_of_gt h,not_lt.mpr h.le,eq,eq_comm]
  have ex (x : C) : (signed s x.val)^2 =
      ∑ i ∈ s, ∑ j ∈ s, sign (x.val i)*sign (x.val j) := by
    simp only [signed,pow_two,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [ex]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  simp_rw [mean_two,split,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [show (∑ i ∈ s, ∑ j ∈ s, p j i) = _ from (Finset.sum_comm (s:=s) (t:=s) (f:=fun i j => p j i))]
  simp [dp, two_mul, add_assoc]

def noTriple {n : ℕ} (C : BinaryCode n) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, column C i + column C j + column C k ≠ 0

theorem signed_third {n : ℕ} (C : BinaryCode n) (s : Finset (Fin n)) :
    ∑ x : C, (signed s x.val)^3 =
       ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
         if column C i+column C j+column C k=0 then (2:ℤ)^rank C else 0 := by
  have ex (x : C) : (signed s x.val)^3 = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
      sign (x.val i)*sign (x.val j)*sign (x.val k) := by
    simp only [signed,pow_succ,pow_zero,one_mul,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    ring
  simp_rw [ex]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]; enter [2,j]; rw [Finset.sum_comm]
  simp_rw [← sign_add]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  exact mean (column C i+column C j+column C k)

theorem signed_third_nonneg {n : ℕ} (C : BinaryCode n) (s : Finset (Fin n)) :
    0 ≤ ∑ x : C, (signed s x.val)^3 := by
  rw [signed_third]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by split <;> positivity)))

theorem signed_third_zero {n : ℕ} {C : BinaryCode n} {s : Finset (Fin n)} (h : noTriple C s) :
    ∑ x : C, (signed s x.val)^3 = 0 := by
  rw [signed_third]
  exact Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj =>
    Finset.sum_eq_zero (fun k hk => if_neg (h i hi j hj k hk))))

theorem signed_bit (b : F) : sign b = 1-2*(b.val:ℤ) := by revert b; decide

theorem signed_univ {n : ℕ} (x : Word n) : signed Finset.univ x = n-2*(hammingNorm x:ℤ) := by
  simp [signed,signed_bit,norm_eq_sum,Finset.sum_sub_distrib,Finset.mul_sum]

def outside {n : ℕ} (c : Word n) : Finset (Fin n) := Finset.univ.filter fun i => c i=0

theorem outside_card {n : ℕ} (c : Word n) : (outside c).card + hammingNorm c = n := by
  classical
  simpa [outside,hammingNorm] using
    Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i => c i=0)

theorem signed_outside {n : ℕ} (c x : Word n) :
    signed (outside c) x = n - (hammingNorm x : ℤ) - (hammingNorm (x+c) : ℤ) := by
  have bit : ∀ a b : F, (if b=0 then sign a else 0) =
      1 - (a.val : ℤ) - (a+b).val := by decide
  simp [signed,outside,Finset.sum_filter,bit,norm_eq_sum,Finset.sum_sub_distrib]
end Binary58
