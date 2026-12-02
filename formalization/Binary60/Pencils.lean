import Binary60.GlobalBounds
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

noncomputable def pencil {n : ℕ} (C : BinaryCode n) (p : Fin n) :=
  Finset.univ.filter (fun t : Fin n × Fin n => t.1<t.2 ∧ lincol C t.1+lincol C t.2=lincol C p)

noncomputable def valency {n : ℕ} (C : BinaryCode n) (p : Fin n) : ℤ := (pencil C p).card

theorem line_equation {n : ℕ} (C : BinaryCode n) (i j k : Fin n) :
    column C i+column C j+column C k=0 ↔ lincol C i+lincol C j=lincol C k := by
  constructor <;> intro h <;> ext x
  · exact (by decide : ∀ a b c:F, a+b+c=0 → a+b=c) _ _ _ (DFunLike.congr_fun h x)
  · exact (by decide : ∀ a b c:F, a+b=c → a+b+c=0) _ _ _ (DFunLike.congr_fun h x)

theorem pivot_eq {n : ℕ} {C : BinaryCode n} (hf : full C) (p i j : Fin n) :
    (if i<j ∧ lincol C i+lincol C j=lincol C p then (1:ℤ) else 0) =
    lineIndicator C p i j+lineIndicator C i p j+lineIndicator C i j p := by
  have heq (a b d : Fin n) : column C a+column C b+column C d=0 ↔
      column C b+column C d+column C a=0 := by simp only [add_comm,add_assoc,add_left_comm]
  rw [←line_equation]
  unfold lineIndicator
  simp only [add_comm (column C p),add_assoc,add_left_comm] 
  by_cases h : column C i+column C j+column C p=0
  · have neq (a b d : Fin n) (he : column C a+column C b+column C d=0) : a≠b := by
      rintro rfl; apply hf d; ext x
      exact (by decide : ∀ s t:F, s+s+t=0 → t=0) _ _ (DFunLike.congr_fun he x)
    have n1 := neq i p j (by simpa only [add_assoc,add_comm,add_left_comm] using h)
    have n2 := neq j p i (by simpa only [add_assoc,add_comm,add_left_comm] using h)
    have h' := h
    simp only [add_comm,add_assoc,add_left_comm] at h'
    simp only [add_comm,add_assoc,add_left_comm,h',and_true]
    split_ifs <;> omega
  · have h' := h
    simp only [add_comm,add_assoc,add_left_comm] at h'
    simp only [add_comm,add_assoc,add_left_comm,h',and_false,ite_false,add_zero]

theorem valency_sum {n : ℕ} {C : BinaryCode n} (hf : full C) (p : Fin n) :
    valency C p = ∑ i, ∑ j, (lineIndicator C p i j+lineIndicator C i p j+lineIndicator C i j p) := by
  simp only [valency,pencil,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Fintype.sum_prod_type,pivot_eq hf]

private def sum3 {n : ℕ} (v : Fin n → Fin n → Fin n → ℤ) : ℤ := ∑ i,∑ j,∑ k,v i j k

private theorem flip₁ {n : ℕ} (v : Fin n → Fin n → Fin n → ℤ) :
    sum3 (fun i j k => v j i k)=sum3 v := Finset.sum_comm

private theorem cycle₁ {n : ℕ} (v : Fin n → Fin n → Fin n → ℤ) :
    sum3 (fun i j k => v j k i)=sum3 v := by
  unfold sum3
  rw [Finset.sum_comm]
  congr 1; ext j; exact Finset.sum_comm

theorem incidence {n : ℕ} {C : BinaryCode n} (hf : full C) (v : Fin n → ℤ) :
    ∑ p, v p*valency C p=
      ∑ i,∑ j,∑ k,(v i+v j+v k)*lineIndicator C i j k := by
  let L := lineIndicator C
  simp_rw [valency_sum hf,Finset.mul_sum,mul_add]
  simp only [add_mul,Finset.sum_add_distrib]
  have h₂ := flip₁ (fun i j k => v j*L i j k)
  have h₃ := cycle₁ (fun i j k => v k*L i j k)
  change _ + sum3 (fun p i j => v p*L i p j) + sum3 (fun p i j => v p*L i j p) = _
  rw [h₂,h₃]; rfl

theorem total_valency {n : ℕ} {C : BinaryCode n} (hf : full C) :
    ∑ p,valency C p=3*lines C Finset.univ := by
  change _=3*(∑ i,∑ j,∑ k,lineIndicator C i j k)
  simpa only [one_mul,show (1+1+1:ℤ)=3 by decide,←Finset.mul_sum] using incidence hf (fun _ => 1)

theorem exists_pencil3 {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (hbig : 40<lines C Finset.univ) : ∃ p,3≤(pencil C p).card := by
  by_contra! h
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => (show valency C p≤2 by
    dsimp [valency]; have := h p; omega))
  rw [total_valency (projective hk hd).1] at le
  norm_num at le; omega
end Binary60
