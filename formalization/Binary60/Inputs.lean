import Binary58.Statement
import CodeArithmetic.Cubic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

namespace Binary60
open BinaryBasics CodeArithmetic
open scoped BigOperators

/-- The distance-14 input, including all 31 coordinate positions. -/
def D14 : Prop := ¬ ∃ C : Submodule (ZMod 2) (Fin 31 → ZMod 2),
  Module.finrank (ZMod 2) C = 7 ∧ ∀ x ∈ C, x ≠ 0 → 14 ≤ hammingNorm x

def pairedForm {m : ℕ} (μ : ℕ) (h : 2*μ+1 ≤ m) (y : Word m) : F :=
  y ⟨0,by omega⟩ * ∑ j : Fin μ,
    y ⟨2*j.val+1,by have := j.isLt; omega⟩ * y ⟨2*j.val+2,by have := j.isLt; omega⟩

def twoCubics {m : ℕ} (h : 6 ≤ m) (y : Word m) : F :=
  y ⟨0,by omega⟩ * y ⟨1,by omega⟩ * y ⟨2,by omega⟩ +
  y ⟨3,by omega⟩ * y ⟨4,by omega⟩ * y ⟨5,by omega⟩

/-- Kasami--Tokura, in dimensions six and eight, in affine coordinates. -/
def KT : Prop := ∀ m : ℕ, (m = 6 ∨ m = 8) → ∀ f : Word m → F,
  degreeLE 3 f → 0 < mass f → mass f < 2^(m-2) →
  ∃ e : Word m ≃ᵃ[F] Word m,
    (∃ (μ : ℕ) (_ : 1 ≤ μ) (h : 2*μ+1 ≤ m), ∀ x, f x = pairedForm μ h (e x)) ∨
    (∃ h : 6 ≤ m, ∀ x, f x = twoCubics h (e x))

end Binary60
