import Binary58.Global

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

-- An unordered triple is counted once, in increasing index order.
noncomputable def lineIndicator {n : ℕ} (C : BinaryCode n) (i j k : Fin n) : ℤ :=
  if i<j ∧ j<k ∧ column C i+column C j+column C k=0 then 1 else 0

private def tripleSum {n : ℕ} (f : Fin n → Fin n → Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, ∑ k, f i j k

noncomputable def lineCount {n : ℕ} (C : BinaryCode n) : ℤ := tripleSum (lineIndicator C)

private theorem swap12 {n} (f : Fin n → Fin n → Fin n → ℤ) :
    tripleSum (fun i j k => f j i k)=tripleSum f := Finset.sum_comm

private theorem swap23 {n} (f : Fin n → Fin n → Fin n → ℤ) :
    tripleSum (fun i j k => f i k j)=tripleSum f := by
  apply Finset.sum_congr rfl; intro i _
  exact Finset.sum_comm

private theorem permuted_sum {n} (p : Fin n → Fin n → Fin n → ℤ) :
    tripleSum (fun i j k => p i j k+p j i k+p i k j+p k i j+p j k i+p k j i) =
      6*tripleSum p := by
  have h1 := swap12 p
  have h2 := swap23 p
  have h3 := (swap23 (fun i j k => p j i k)).trans h1
  have h4 := (swap12 (fun i j k => p i k j)).trans h2
  have h5 := (swap12 (fun i j k => p k i j)).trans h3
  unfold tripleSum at *
  simp only [Finset.sum_add_distrib]
  linarith only [h1,h2,h3,h4,h5]

theorem third_by_lines {n : ℕ} {C : BinaryCode n} (hf : full C) :
    ∑ x : C, (signed Finset.univ x.val)^3 = (2:ℤ)^rank C * (6*lineCount C) := by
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
  exact congrArg ((2:ℤ)^rank C * ·) (permuted_sum p)

/-- The integer used in (A1) and (A2) is half the actual number of zero-sum triples. -/
theorem lineCount_eq_twice {C : BinaryCode 58} (hk : rank C=7) (hf : full C)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val)
    (hs : ∀ x : C, hammingNorm x.val ∈ ({0,28,32,36,40,44,48} : Finset ℕ)) :
    lineCount C=2*halfLines C := by
  have hc : Fintype.card C = 128 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=7 from hk]; decide
  obtain ⟨_,_,e⟩ := centered (α:=C) Finset.univ (fun x => signed Finset.univ x.val)
    (fun x => excess x.val) 8 (fun x => by rw [signed_univ,weight_eq (four x)]; norm_num; ring)
  obtain ⟨m1,m2,_⟩ := global_raw hk hf four
  have m3 := (shifted58 hk hf four hs).2.2.2.2
  rw [third_by_lines hf,hk,m1,m2,m3,Finset.card_univ,hc] at e
  norm_num1 at e
  linarith
end Binary58
