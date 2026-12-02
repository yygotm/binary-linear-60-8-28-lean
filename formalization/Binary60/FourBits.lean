import CodeArithmetic.Walsh
import Mathlib.Tactic
namespace Binary60
namespace FourBits
open BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192

def below (z : Word 4) := Finset.univ.filter (fun t : Word 4 => ∀ i, t i=1 → z i=1)
def misses (z x : Word 4) : Prop := ∀ i, z i=1 → x i=0
instance (z x : Word 4) : Decidable (misses z x) := inferInstanceAs (Decidable (∀ i, z i=1 → x i=0))

private theorem sub_chars : ∀ z : Word 4, hammingNorm z=3 → ∀ x : Word 4,
    (∑ t ∈ below z, sign (dot t x))=8*(if misses z x then 1 else 0) := by decide

private theorem sub_masks : ∀ z : Word 4, hammingNorm z=3 →
    0∈below z ∧ z∈below z ∧ z≠0 ∧ ∀ t∈below z, t≠0 → t≠z → hammingNorm t≤2 := by decide

private theorem submode (f : Word 4 → ℤ) (zero : walsh f 0=8)
    (low : ∀ t, t≠0 → hammingNorm t≤2 → walsh f t=0)
    {z} (hz : hammingNorm z=3) : 8 ∣ 8+walsh f z := by
  obtain ⟨h0,hm,hn,hr⟩ := sub_masks z hz
  have pt (t) (ht : t∈below z) : walsh f t=(if t=0 then 8 else 0)+(if t=z then walsh f z else 0) := by
    by_cases h : t=0
    · subst t; simp [zero,Ne.symm hn]
    by_cases e : t=z
    · subst t; simp [hn]
    simp [h,e,low t h (hr t ht h e)]
  have eq := Finset.sum_congr rfl pt
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',h0,hm,if_true] at eq
  rw [←eq]
  unfold walsh
  rw [Finset.sum_comm]
  refine ⟨∑ x, f x*(if misses z x then 1 else 0),?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [←Finset.mul_sum,sub_chars z hz]; ring

theorem sign_cases (a : F) : sign a=1 ∨ sign a= -1 := by unfold sign; split <;> simp

theorem magnitude {n} {f : Word n → ℤ} (pos : ∀ x,0≤f x) (z : Word n) :
    -(∑ x,f x)≤walsh f z ∧ walsh f z≤∑ x,f x := by
  have both (x) : -f x≤f x*sign (dot z x) ∧ f x*sign (dot z x)≤f x := by
    rcases sign_cases (dot z x) with h|h <;> rw [h] <;> have := pos x <;> constructor <;> linarith
  exact ⟨(Finset.sum_neg_distrib (s:=Finset.univ) f).symm.le.trans (Finset.sum_le_sum (fun x _ => (both x).1)),
    Finset.sum_le_sum (fun x _ => (both x).2)⟩

theorem walsh_zero {n} (f : Word n → ℤ) : walsh f 0=∑ x,f x := by simp [walsh,dot,sign]

/-- An extremal Fourier coefficient confines all positive mass to one side. -/
theorem extreme_product {n} {f : Word n → ℤ} (pos : ∀ x,0≤f x) {z : Word n} {s : ℤ}
    (ss : s=1 ∨ s= -1) (sat : walsh f z=s*(∑ x,f x)) (w : Word n) :
    walsh f (z+w)=s*walsh f w := by
  have non (x : Word n) : 0≤f x-s*(f x*sign (dot z x)) := by
    rcases ss with h|h <;> rcases sign_cases (dot z x) with u|u <;> rw [h,u] <;> have := pos x <;> linarith
  have eq : (∑ x,(f x-s*(f x*sign (dot z x))))=0 := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←walsh,sat]; rcases ss with rfl|rfl <;> ring
  have lin (x : Word n) : f x*sign (dot z x)=s*f x := by
    have p := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => non x)).mp eq x (Finset.mem_univ _)
    rcases ss with rfl|rfl <;> linarith
  unfold walsh; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [dot_add_left,sign_add,←mul_assoc,lin]; ring

def ones : Word 4 := fun _ => 1

private theorem mask_arithmetic : ∀ z w : Word 4,
    3≤hammingNorm z → 3≤hammingNorm w → z≠w →
    z+w≠0 ∧ hammingNorm (z+w)≤2 := by decide

theorem array_spectrum {f : Word 4 → ℤ} (pos : ∀ x,0≤f x) (total : (∑ x,f x)=8)
    (low : ∀ t, t≠0 → hammingNorm t≤2 → walsh f t=0) :
    ∃ z, 3≤hammingNorm z ∧ (walsh f z=8 ∨ walsh f z= -8) ∧
      ∀ w, w≠0 → w≠z → walsh f w=0 := by
  have z0 := (walsh_zero f).trans total
  have bound (z) := magnitude pos z
  simp only [total] at bound
  have exists_high : ∃ z, 3≤hammingNorm z ∧ (walsh f z=8 ∨ walsh f z= -8) := by
    by_cases h : ∃ z, hammingNorm z=3 ∧ walsh f z≠0
    · obtain ⟨z,hz,hn⟩ := h
      have div := submode f z0 low hz
      have b := bound z
      exact ⟨z,hz.ge,by omega⟩
    push_neg at h
    have all (w:Word 4) : w=0 ∨ w=ones ∨ hammingNorm w=3 ∨ w≠0 ∧ hammingNorm w≤2 := by
      exact (by decide : ∀ w:Word 4, w=0 ∨ w=ones ∨ hammingNorm w=3 ∨ w≠0 ∧ hammingNorm w≤2) w
    have pt (w : Word 4) : walsh f w=(if w=0 then 8 else 0)+(if w=ones then walsh f ones else 0) := by
      have n : ones≠0 := by decide
      by_cases e : w=0
      · simp [e,z0,Ne.symm n]
      by_cases v : w=ones
      · simp [v,n]
      rcases all w with a|a|a|a
      · contradiction
      · contradiction
      · simp [e,v,h w a]
      · simp [e,v,low w a.1 a.2]
    have inv := walsh_inversion f 0
    rw [walsh_zero] at inv
    rw [Finset.sum_congr (s₁:=Finset.univ) rfl (fun w _ => pt w)] at inv
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at inv
    have b := bound ones
    exact ⟨ones,by decide,by omega⟩
  obtain ⟨z,hz,h⟩ := exists_high
  refine ⟨z,hz,h,?_⟩
  intro w hw ne
  by_cases sm : hammingNorm w≤2
  · exact low w hw sm
  obtain ⟨neq,small⟩ := mask_arithmetic z w hz (by omega) ne.symm
  have vanish := low _ neq small
  rcases h with e|e
  · have p := extreme_product pos (z:=z) (s:=1) (Or.inl rfl) (by rw [e,total]; decide) w
    omega
  · have p := extreme_product pos (z:=z) (s:= -1) (Or.inr rfl) (by rw [e,total]; decide) w
    omega
end FourBits
end Binary60
