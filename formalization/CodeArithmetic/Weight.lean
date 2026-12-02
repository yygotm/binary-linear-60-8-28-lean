import BinaryBasics.Basic

open scoped BigOperators
namespace CodeArithmetic
open BinaryBasics
abbrev F := ZMod 2

def overlap {n : ℕ} (x y : Word n) : ℕ :=
  ∑ i, (x i * y i).val

theorem norm_eq_sum {n : ℕ} (x : Word n) : hammingNorm x = ∑ i, (x i).val := by
  rw [hammingNorm, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  generalize x i = b
  fin_cases b <;> decide

theorem weight_add {n : ℕ} (x y : Word n) :
    hammingNorm (x+y) + 2 * overlap x y = hammingNorm x + hammingNorm y := by
  simp only [norm_eq_sum, overlap, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  generalize x i = a
  generalize y i = b
  fin_cases a <;> fin_cases b <;> decide

theorem overlap_mod {n : ℕ} (x y : Word n) :
    (overlap x y : F) = ∑ i, x i * y i := by simp [overlap]

theorem overlap_self {n : ℕ} (x : Word n) : overlap x x = hammingNorm x := by
  rw [norm_eq_sum, overlap]
  apply Finset.sum_congr rfl
  intro i _
  generalize x i = a
  fin_cases a <;> decide

theorem even_intersection {n : ℕ} {C : BinaryCode n} (h : IsSelfOrthogonal C)
    (x y : C) : 2 ∣ overlap x.val y.val := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [overlap_mod]
  exact h _ x.property _ y.property

theorem even_weight {n : ℕ} {C : BinaryCode n} (h : IsSelfOrthogonal C) (x : C) :
    2 ∣ hammingNorm x.val := by
  simpa only [overlap_self] using even_intersection h x x

/-- On a self-orthogonal code the half-weight parity is linear. -/
def halfWeight {n : ℕ} (C : BinaryCode n) (h : IsSelfOrthogonal C) : C →ₗ[F] F where
  toFun x := (hammingNorm x.val / 2 : ℕ)
  map_add' x y := by
    have hw := weight_add x.val y.val
    obtain ⟨a,ha⟩ := even_weight h x
    obtain ⟨b,hb⟩ := even_weight h y
    obtain ⟨k,hk⟩ := even_intersection h x y
    change ((hammingNorm (x.val+y.val) / 2 : ℕ) : F) = _ + _
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
    change _ % 2 = _ % 2
    omega
  map_smul' r x := by
    have casesF : ∀ r : F, r = 0 ∨ r = 1 := by decide
    rcases casesF r with rfl | rfl <;> simp

theorem mem_halfWeight_ker {n : ℕ} {C : BinaryCode n} (h : IsSelfOrthogonal C) (x : C) :
    x ∈ (halfWeight C h).ker ↔ 4 ∣ hammingNorm x.val := by
  change (((hammingNorm x.val / 2 : ℕ) : F) = 0) ↔ _
  rw [ZMod.natCast_eq_zero_iff]
  have := even_weight h x
  omega

theorem halfWeight_control :
    let x : Word 4 := ![1,1,0,0]
    let y : Word 4 := ![1,0,1,0]
    (∑ i, x i*y i) = 1 ∧ hammingNorm x = 2 ∧ hammingNorm y = 2 ∧ hammingNorm (x+y) = 2 := by
  decide

end CodeArithmetic
