import CodeArithmetic.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators
namespace CodeArithmetic
open BinaryBasics

/-- Projection onto the coordinates outside the support; deleted coordinates are padded by zero. -/
def puncture {n : ℕ} (c : Word n) (C : BinaryCode n) : C →ₗ[F] Word n where
  toFun x i := if c i = 0 then x.val i else 0
  map_add' x y := by ext i; by_cases h : c i = 0 <;> simp [h]
  map_smul' r x := by ext i; by_cases h : c i = 0 <;> simp [h]

theorem projected_pair {n : ℕ} {C : BinaryCode n} (c x : C) :
    hammingNorm x.val + hammingNorm (x.val+c.val) =
      hammingNorm c.val + 2 * hammingNorm (puncture c.val C x) := by
  simp only [norm_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (x.val i).val + (x.val i + c.val i).val =
    (c.val i).val + 2 * (if c.val i = 0 then x.val i else 0).val
  have tab : ∀ a b : F, a.val + (a+b).val = b.val + 2 * (if b = 0 then a else 0).val := by decide
  exact tab _ _

theorem self_puncture {n : ℕ} {C : BinaryCode n} (c : C) : puncture c.val C c = 0 := by
  ext i
  change (if c.val i = 0 then c.val i else 0) = 0
  split_ifs <;> simp_all

private theorem sum_nonzero {n : ℕ} {C : BinaryCode n} {x c : C} (h : x ≠ c) :
    x.val + c.val ≠ 0 := by
  intro hz
  apply h; apply Subtype.ext; funext i
  have tab : ∀ a b : F, a + b = 0 → a = b := by decide
  exact tab _ _ (congrFun hz i)

theorem residual_ker {n d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (c : C) (hw : hammingNorm c.val < 2*d) :
    (puncture c.val C).ker = Submodule.span F {c} := by
  apply le_antisymm
  · intro x hx
    by_cases hx0 : x = 0
    · simpa [hx0] using (Submodule.zero_mem (Submodule.span F {c}))
    by_cases hxc : x = c
    · simpa [hxc] using Submodule.mem_span_singleton_self (R := F) c
    have h1 := hd x.val x.property (fun e => hx0 (Subtype.ext e))
    have h2 := hd (x.val+c.val) (C.add_mem x.property c.property) (sum_nonzero hxc)
    have he := projected_pair c x
    change puncture c.val C x = 0 at hx
    rw [hx] at he
    simp at he
    omega
  · apply Submodule.span_le.mpr
    simpa using self_puncture c

theorem residual_dimension {n d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (c : C) (hc : c ≠ 0) (hw : hammingNorm c.val < 2*d) :
    Module.finrank F (puncture c.val C).range + 1 = Module.finrank F C := by
  have he := (puncture c.val C).finrank_range_add_finrank_ker
  rwa [residual_ker hd c hw, finrank_span_singleton hc] at he

theorem residual_distance {n d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (c : C) : HasMinDistanceAtLeast (puncture c.val C).range (d - hammingNorm c.val / 2) := by
  rintro _ ⟨x,rfl⟩ hn
  have h0 : x ≠ 0 := by rintro rfl; simp at hn
  have hxc : x ≠ c := by rintro rfl; exact hn (self_puncture _)
  have h1 := hd x.val x.property (fun e => h0 (Subtype.ext e))
  have h2 := hd (x.val+c.val) (C.add_mem x.property c.property) (sum_nonzero hxc)
  have he := projected_pair c x
  omega

theorem residual_even {n : ℕ} {C : BinaryCode n} (h : IsSelfOrthogonal C) (c : C)
    (y : (puncture c.val C).range) : 2 ∣ hammingNorm y.val := by
  obtain ⟨x,hx⟩ := y.property
  rw [← hx]
  have split : hammingNorm (puncture c.val C x) + overlap x.val c.val = hammingNorm x.val := by
    simp only [norm_eq_sum, overlap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have tab : ∀ a b : F, (if b = 0 then a else 0).val + (a*b).val = a.val := by decide
    exact tab _ _
  have := even_intersection h x c
  have := even_weight h x
  omega

end CodeArithmetic
