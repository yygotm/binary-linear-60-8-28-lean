import CodeArithmetic.Walsh
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators Classical
namespace CodeArithmetic
open BinaryBasics

/-- The polar equation retains the constant of the Boolean polynomial. -/
def HasPolar {m : ℕ} (q : Word m → F) (B : Word m →ₗ[F] Word m) : Prop :=
  ∀ x a, q (x+a) = q x + (q a + q 0) + dot x (B a)

theorem sign_sq (a : F) : sign a * sign a = 1 := by fin_cases a <;> decide

private def radChar {m : ℕ} {q : Word m → F} {B : Word m →ₗ[F] Word m}
    (h : HasPolar q B) : B.ker →+ F where
  toFun a := q a.val + q 0
  map_zero' := by
    have tab : ∀ x : F, x+x=0 := by decide
    exact tab _
  map_add' a b := by
    change q (a.val+b.val) + q 0 = _
    rw [h a.val b.val, show B b.val = 0 from b.property]
    simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    abel

theorem gauss_squared {m : ℕ} {q : Word m → F} {B : Word m →ₗ[F] Word m}
    (h : HasPolar q B) :
    (∑ x, sign (q x))^2 = 0 ∨
    (∑ x, sign (q x))^2 = (2:ℤ)^(2*m-Module.finrank F B.range) := by
  classical
  have pairs : (∑ x, sign (q x))^2 =
      ∑ x, ∑ a, sign (q x) * sign (q (x+a)) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    exact (Equiv.sum_comp (Equiv.addLeft x) (fun a => sign (q x) * sign (q a))).symm
  have product (x a : Word m) : sign (q x) * sign (q (x+a)) =
      sign (q a+q 0) * sign (dot x (B a)) := by
    rw [h x a, sign_add, sign_add]
    calc
      _ = (sign (q x)*sign (q x)) * (sign (q a+q 0)*sign (dot x (B a))) := by ring
      _ = _ := by rw [sign_sq,one_mul]
  rw [pairs, Finset.sum_comm]
  simp_rw [product, ← Finset.mul_sum, char_orthogonal]
  have sub : ∑ a : Word m, sign (q a+q 0) * (if B a = 0 then (2:ℤ)^m else 0) =
      (∑ a : B.ker, sign ((radChar h) a)) * (2:ℤ)^m := by
    rw [Finset.sum_mul]
    let f := fun a : Word m => sign (q a + q 0) * (2:ℤ)^m
    change _ = ∑ a : B.ker, f a.val
    rw [← Finset.sum_subtype (Finset.univ.filter (fun a : Word m => a ∈ B.ker))
      (fun a => by simp : ∀ a : Word m, a ∈ Finset.univ.filter (fun z => z ∈ B.ker) ↔ a ∈ B.ker) f,
      Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases hb : B a = 0 <;> simp [LinearMap.mem_ker, hb, f]
  rw [sub, char_sum]
  split_ifs
  · right
    rw [Module.card_eq_pow_finrank (K := F)]
    have hh := B.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hh
    have he : 2*m-Module.finrank F B.range = Module.finrank F B.ker+m := by omega
    simp [he, pow_add]
  · left; simp

theorem signed_weight {m : ℕ} (q : Word m → F) :
    (∑ x, sign (q x)) = (2:ℤ)^m - 2 * ∑ x, ((q x).val : ℤ) := by
  have val : ∀ a : F, sign a = 1 - 2*(a.val : ℤ) := by decide
  simp_rw [val]
  simp [Finset.sum_sub_distrib, Finset.mul_sum, Fintype.card_fun]

end CodeArithmetic
