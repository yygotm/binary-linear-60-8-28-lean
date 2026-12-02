import CodeArithmetic.Weight

open scoped BigOperators
namespace CodeArithmetic
open BinaryBasics
open scoped Classical

def sign (b : F) : ℤ := if b = 0 then 1 else -1

theorem sign_add (a b : F) : sign (a+b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> decide

def dot {n : ℕ} (x y : Word n) : F := ∑ i, x i * y i

theorem dot_comm {n : ℕ} (x y : Word n) : dot x y = dot y x := by simp [dot, mul_comm]
theorem dot_add_left {n : ℕ} (x y z : Word n) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
theorem dot_add_right {n : ℕ} (x y z : Word n) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

/-- Sum a binary additive character by translating by a point on which it is negative. -/
theorem char_sum {G : Type*} [AddCommGroup G] [Fintype G] (l : G →+ F) :
    ∑ x : G, sign (l x) = (if l = 0 then (Fintype.card G : ℤ) else 0) := by
  classical
  split_ifs with h
  · simp [h, sign]
  · obtain ⟨a,ha⟩ : ∃ a, l a ≠ 0 := by
      by_contra! hall
      exact h (AddMonoidHom.ext fun x => hall x)
    have neg : sign (l a) = -1 := by simp [sign, ha]
    have eqn := Equiv.sum_comp (Equiv.addRight a) (fun x : G => sign (l x))
    simp only [Equiv.coe_addRight, map_add, sign_add, neg, mul_neg, mul_one,
      Finset.sum_neg_distrib] at eqn
    omega

def dotHom {n : ℕ} (a : Word n) : Word n →+ F where
  toFun x := dot x a
  map_zero' := by simp [dot]
  map_add' x y := dot_add_left x y a

theorem dotHom_eq_zero {n : ℕ} (a : Word n) : dotHom a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext i
    have hx := DFunLike.congr_fun h (Pi.single i 1)
    simpa [dotHom, dot, Pi.single_apply] using hx
  · rintro rfl
    ext x
    simp [dotHom, dot]

theorem char_orthogonal {n : ℕ} (a : Word n) :
    ∑ x, sign (dot x a) = if a = 0 then (2:ℤ)^n else 0 := by
  have h := char_sum (dotHom a)
  simp only [dotHom_eq_zero] at h
  simpa [dotHom, Fintype.card_fun] using h

def walsh {n : ℕ} (f : Word n → ℤ) (a : Word n) : ℤ := ∑ x, f x * sign (dot a x)

theorem add_eq_zero_iff_eq {n : ℕ} (x y : Word n) : x+y = 0 ↔ x = y := by
  have hz : ∀ a b : ZMod 2, (a + b = 0 ↔ a = b) := by decide
  constructor
  · intro h; funext i; exact (hz _ _).mp (congrFun h i)
  · rintro rfl; funext i; exact (hz _ _).mpr rfl

theorem walsh_inversion {n : ℕ} (f : Word n → ℤ) (y : Word n) :
    walsh (walsh f) y = (2:ℤ)^n * f y := by
  classical
  unfold walsh
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, f x * ∑ a, sign (dot a (x+y)) := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [dot_add_right, sign_add, dot_comm y a, mul_assoc]
    _ = _ := by simp [char_orthogonal, add_eq_zero_iff_eq, mul_ite, mul_comm]

theorem walsh_pairing {n : ℕ} (f g : Word n → ℤ) :
    ∑ a, walsh f a * g a = ∑ x, f x * walsh g x := by
  classical
  unfold walsh
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro a _
  rw [dot_comm a x]; ring

theorem parseval {n : ℕ} (f : Word n → ℤ) :
    ∑ a, (walsh f a)^2 = (2:ℤ)^n * ∑ x, (f x)^2 := by
  calc
    _ = ∑ a, walsh f a * walsh f a := by simp [pow_two]
    _ = ∑ x, f x * walsh (walsh f) x := walsh_pairing _ _
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [walsh_inversion]; ring

end CodeArithmetic
