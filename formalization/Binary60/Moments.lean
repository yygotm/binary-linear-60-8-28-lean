import Binary58.LineCount
set_option maxRecDepth 8192
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private def sum3 {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℤ) : ℤ :=
  ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k


private theorem swap12 {n} (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℤ) :
    sum3 s (fun i j k => f j i k)=sum3 s f := Finset.sum_comm

private theorem swap23 {n} (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℤ) :
    sum3 s (fun i j k => f i k j)=sum3 s f := by
  apply Finset.sum_congr rfl; intro i _
  exact Finset.sum_comm

private theorem permuted_sum {n} (s : Finset (Fin n)) (p : Fin n → Fin n → Fin n → ℤ) :
    sum3 s (fun i j k => p i j k+p j i k+p i k j+p k i j+p j k i+p k j i) =
      6*sum3 s p := by
  have h1 := swap12 s p
  have h2 := swap23 s p
  have h3 := (swap23 s (fun i j k => p j i k)).trans h1
  have h4 := (swap12 s (fun i j k => p i k j)).trans h2
  have h5 := (swap12 s (fun i j k => p k i j)).trans h3
  unfold sum3 at *
  simp only [Finset.sum_add_distrib]
  linarith only [h1,h2,h3,h4,h5]

noncomputable def lines {n : ℕ} (C : BinaryCode n) (s : Finset (Fin n)) : ℤ := sum3 s (lineIndicator C)

theorem third_by_lines_on {n : ℕ} {C : BinaryCode n} (hf : full C) (s : Finset (Fin n)) :
    ∑ x : C, (signed s x.val)^3 = (2:ℤ)^rank C * (6*lines C s) := by
  let p := lineIndicator C
  have point (i j k : Fin n) : (if column C i+column C j+column C k=0 then (2:ℤ)^rank C else 0) =
      (2:ℤ)^rank C * (p i j k+p j i k+p i k j+p k i j+p j k i+p k j i) := by
    by_cases h : column C i+column C j+column C k=0
    · have neq (a b d : Fin n) (rel : column C a + column C b + column C d=0) : a≠b := by
        rintro rfl
        apply hf d; ext x
        have h' : x.val a+x.val a+x.val d=0 := DFunLike.congr_fun rel x
        have bit : ∀ u v : F, u+u+v=0 → v=0 := by decide
        exact bit _ _ h'
      have ab := neq i j k h
      have ac := neq i k j (by simpa only [add_comm,add_assoc,add_left_comm] using h)
      have bc := neq j k i (by simpa only [add_comm,add_assoc,add_left_comm] using h)
      have h' := h
      simp only [add_comm,add_assoc,add_left_comm] at h'
      simp only [if_pos h,p,lineIndicator,add_comm,add_assoc,add_left_comm,h',and_true]
      split_ifs <;> first | omega | ring
    · have h' := h
      simp only [add_comm,add_assoc,add_left_comm] at h'
      simp only [if_neg h,p,lineIndicator,add_comm,add_assoc,add_left_comm,h',and_false,ite_false,
        add_zero,mul_zero]
  rw [signed_third]
  simp_rw [point,← Finset.mul_sum]
  exact congrArg ((2:ℤ)^rank C * ·) (permuted_sum s p)


theorem lines_nonneg {n : ℕ} (C : BinaryCode n) (s : Finset (Fin n)) : 0 ≤ lines C s := by
  unfold lines sum3 lineIndicator
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> decide

theorem dup_zero {n : ℕ} {C : BinaryCode n} (hi : Function.Injective (column C)) (s : Finset (Fin n)) :
    dup C s = 0 := by
  suffices (dupSet C s)=∅ by simp [dup,this]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ h
  obtain ⟨hlt,he⟩ := (Finset.mem_filter.mp h).2
  exact (ne_of_lt hlt) (hi he)

theorem shift_power {α : Type*} (s : Finset α) (v T : α → ℤ) (a b : ℤ)
    (hv : ∀ x, v x = a-b*T x) :
    (∑ x ∈ s, v x) = a*s.card - b * ∑ x ∈ s, T x ∧
    (∑ x ∈ s, (v x)^2) = a^2*s.card - (2*a*b) * (∑ x ∈ s, T x) + b^2 * ∑ x ∈ s, (T x)^2 ∧
    (∑ x ∈ s, (v x)^3) = a^3*s.card - (3*a^2*b) * (∑ x ∈ s, T x) +
      (3*a*b^2) * (∑ x ∈ s, (T x)^2) - b^3 * ∑ x ∈ s, (T x)^3 := by
  have h2 (x) : (v x)^2=a^2-(2*a*b)*T x+b^2*(T x)^2 := by rw [hv]; ring
  have h3 (x) : (v x)^3=a^3-(3*a^2*b)*T x+(3*a*b^2)*(T x)^2-b^3*(T x)^3 := by rw [hv]; ring
  constructor
  · simp_rw [hv]; simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]; ring
  constructor
  · simp_rw [h2]; simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]; ring
  · simp_rw [h3]; simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]; ring

/-- Shifted moments including the zero word, whose excess is -7. -/
theorem global {C : BinaryCode 60} (hk : rank C=8) (hf : full C) (hi : Function.Injective (column C))
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) :
    (∑ x : C, excess x.val) = 128 ∧
    (∑ x : C, (excess x.val)^2) = 304 ∧
    (∑ x : C, (excess x.val)^3) = 392-3*lines C Finset.univ := by
  have hc : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=8 from hk]; decide
  have h (x : C) : signed Finset.univ x.val = 4-8*excess x.val := by
    rw [signed_univ,weight_eq (four x)]; norm_num; ring
  obtain ⟨p,q,r⟩ := shift_power (α:=C) Finset.univ (fun x => signed Finset.univ x.val)
    (fun x => excess x.val) 4 8 h
  rw [signed_first hf] at p
  rw [signed_second,dup_zero hi,hk] at q
  rw [third_by_lines_on hf,hk] at r
  simp only [Finset.card_univ,Fintype.card_fin,hc] at p q r
  norm_num1 at p q r
  omega
end Binary60
