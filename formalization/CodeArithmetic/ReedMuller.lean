import CodeArithmetic.Cubic

open scoped BigOperators Classical
namespace CodeArithmetic
open BinaryBasics

/-- The square-free monomial on the indicated coordinates. -/
def mono {n : ℕ} (s : Finset (Fin n)) (x : Word n) : F :=
  if ∀ i ∈ s, x i = 1 then 1 else 0

theorem mono_mass {n : ℕ} (s : Finset (Fin n)) : mass (mono s) = 2^(n-s.card) := by
  let t := fun i : Fin n => if i ∈ s then ({1} : Finset F) else Finset.univ
  have setEq : Finset.univ.filter (fun x : Word n => ∀ i ∈ s, x i=1) = Fintype.piFinset t := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i; by_cases hi : i ∈ s <;> simp [t,hi,h]
    · intro h i hi; simpa [t,hi] using h i
  have bits (x : Word n) : (mono s x).val = if ∀ i ∈ s, x i=1 then 1 else 0 := by
    unfold mono; split_ifs <;> rfl
  rw [mass]; simp_rw [bits]
  rw [← Finset.card_filter, setEq,Fintype.card_piFinset]
  have ct (i : Fin n) : (t i).card = if i ∈ s then 1 else 2 := by
    by_cases hi : i ∈ s <;> simp [t,hi,F]
  simp_rw [ct]
  rw [Finset.prod_ite]; simp [Finset.filter_not, Finset.card_sdiff_of_subset]

theorem mono_mul {n : ℕ} (s t : Finset (Fin n)) (x : Word n) :
    mono s x * mono t x = mono (s ∪ t) x := by
  simp only [mono,Finset.mem_union, or_imp, forall_and]
  split_ifs <;> first | decide | tauto

private theorem mono_pair_even (s t : Finset (Fin 8)) (hs : s.card ≤ 3) (ht : t.card ≤ 3) :
    (∑ x : Word 8, mono s x * mono t x) = 0 := by
  simp_rw [mono_mul]
  have hm := mono_mass (s ∪ t)
  have hu := Finset.card_union_le s t
  have hd : 2 ∣ 2^(8-(s∪t).card) := dvd_pow_self 2 (by omega)
  rw [← hm] at hd
  have cast := (ZMod.natCast_eq_zero_iff (mass (mono (s ∪ t))) 2).mpr hd
  simpa only [mass, Nat.cast_sum, ZMod.natCast_zmod_val] using cast

/-- Divisibility for every square-free ANF of degree at most three in eight variables. -/
theorem rm38_dvd (A : Finset (Finset (Fin 8))) (h : ∀ s ∈ A, s.card ≤ 3) :
    4 ∣ mass (fun x : Word 8 => ∑ s ∈ A, mono s x) := by
  induction A using Finset.induction_on with
  | empty => simp [mass]
  | insert s A hs ih =>
    have ds := h s (Finset.mem_insert_self _ _)
    have ha : ∀ t ∈ A, t.card ≤ 3 := fun t ht => h t (Finset.mem_insert_of_mem ht)
    have one : 4 ∣ mass (mono s) := by
      rw [mono_mass]; exact pow_dvd_pow 2 (show 2 ≤ 8-s.card by omega)
    have old := ih ha
    let u := fun x : Word 8 => ∑ t ∈ A, mono t x
    change 4 ∣ mass u at old
    have orth : ∑ x : Word 8, mono s x*u x = 0 := by
      simp only [u,Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun t ht => mono_pair_even s t ds (ha t ht)
    have even : 2 ∣ ∑ x : Word 8, (mono s x*u x).val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_sum, ZMod.natCast_zmod_val] using orth
    have tab : ∀ a b : F, (a+b).val + 2*(a*b).val = a.val+b.val := by decide
    have eqn : mass (fun x => mono s x + u x) + 2 * (∑ x : Word 8, (mono s x*u x).val) =
        mass (mono s) + mass u := by
      simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib, tab]
    simp only [Finset.sum_insert hs]
    change 4 ∣ mass (fun x => mono s x + u x)
    omega

end CodeArithmetic
