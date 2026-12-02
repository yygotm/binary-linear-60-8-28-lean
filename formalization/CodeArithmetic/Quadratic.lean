import CodeArithmetic.Cubic
import CodeArithmetic.Gauss
import Mathlib.Data.Nat.Factorization.Defs

open scoped BigOperators Classical
namespace CodeArithmetic
open BinaryBasics

def polar {m : ℕ} (q : Word m → F) (x a : Word m) : F := q (x+a)-q x-q a+q 0

theorem polar_symmetric {m : ℕ} (q : Word m → F) (x a : Word m) :
    polar q x a = polar q a x := by unfold polar; rw [add_comm x a]; ring

private theorem polar_add {m : ℕ} {q : Word m → F} (h : degreeLE 2 q) (a x y : Word m) :
    polar q (x+y) a = polar q x a + polar q y a := by
  have he := h a y x 0
  simp only [diff,zero_add] at he
  unfold polar
  linear_combination he

private def polarHom {m : ℕ} {q : Word m → F} (h : degreeLE 2 q) (a : Word m) : Word m →+ F where
  toFun x := polar q x a
  map_zero' := by simp only [polar,zero_add]; ring
  map_add' _ _ := polar_add h _ _ _

def polarMap {m : ℕ} {q : Word m → F} (h : degreeLE 2 q) : Word m →ₗ[F] Word m where
  toFun a i := polar q (Pi.single i 1) a
  map_add' a b := by
    funext i
    change polar q _ (a+b) = polar q _ a + polar q _ b
    simp only [polar_symmetric q (Pi.single i 1) _, polar_add h]
  map_smul' r a := by
    have tab : ∀ r : F, r=0 ∨ r=1 := by decide
    rcases tab r with rfl|rfl <;> ext i <;> simp [polar]
    exact (by decide : ∀ v : F, v+v=0) _

theorem hasPolar_of_degree {m : ℕ} {q : Word m → F} (h : degreeLE 2 q) : HasPolar q (polarMap h) := by
  intro x a
  have hx : (∑ i, Pi.single i (x i)) = x := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  have he := congrArg (polarHom h a) hx
  rw [map_sum] at he
  have ev (i : Fin m) : (polarHom h a) (Pi.single i (x i)) = x i * (polarMap h a) i := by
    have tab : ∀ b : F, b=0 ∨ b=1 := by decide
    rcases tab (x i) with hb | hb
    · simp [hb]
    · rw [hb,one_mul]; rfl
  simp_rw [ev] at he
  change dot x ((polarMap h) a) = polar q x a at he
  rw [he,polar]
  have de : ∀ u v w t : F, u = v+(w+t)+(u-v-w+t) := by decide
  exact de _ _ _ _

private theorem exponent_even {z : ℤ} {e : ℕ} (h : z^2 = (2:ℤ)^e) : 2 ∣ e := by
  have ht : z.natAbs^2 = 2^e := by simpa only [Int.natAbs_pow, show (2:ℤ).natAbs = 2 by rfl] using congrArg Int.natAbs h
  have hf := congrArg (fun n : ℕ => n.factorization 2) ht
  simp only [Nat.prime_two.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
    nsmul_eq_mul,Finsupp.single_eq_same] at hf
  exact ⟨_, hf.symm⟩

/-- Doubled weights avoid an exceptional exponent in dimension zero. -/
theorem quadratic_weights {m : ℕ} {q : Word m → F} (h : degreeLE 2 q) :
    let r := Module.finrank F (polarMap h).range
    let twice := (2:ℤ)*(mass q : ℤ)
    twice = (2:ℤ)^m ∨ twice = (2:ℤ)^m - 2^(m-r/2) ∨ twice = (2:ℤ)^m + 2^(m-r/2) := by
  let r := Module.finrank F (polarMap h).range
  let w := (2:ℤ)*(mass q : ℤ)
  change w = _ ∨ w = _ - 2^(m-r/2) ∨ w = _ + 2^(m-r/2)
  have hw : (∑ x, sign (q x)) = (2:ℤ)^m-w := by simpa [w,mass] using signed_weight q
  have gs := gauss_squared (hasPolar_of_degree h)
  rw [hw] at gs
  rcases gs with hz|he
  · left; nlinarith [sq_nonneg ((2:ℤ)^m-w)]
  · change ((2:ℤ)^m-w)^2 = 2^(2*m-r) at he
    obtain ⟨u,hu⟩ := exponent_even he
    have rank := (polarMap h).finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at rank
    change r + _ = m at rank
    have exp : 2*m-r = (m-r/2)*2 := by omega
    rw [exp,pow_mul] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh|hh
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

end CodeArithmetic
