import CodeArithmetic.ReedMuller
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open scoped BigOperators Classical
namespace CodeArithmetic
open BinaryBasics

private def bits {m : ℕ} (s : Finset (Fin m)) : Word m := ∑ i ∈ s, Pi.single i 1

private def corner {m : ℕ} (f : Word m → F) (x : Word m) (s : Finset (Fin m)) : F :=
  ∑ t ∈ s.powerset, f (x + bits t)

private theorem corner_insert {m : ℕ} (f : Word m → F) (x : Word m) {s : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ s) :
    corner f x (insert i s) = corner (diff (Pi.single i 1) f) x s := by
  rw [corner,Finset.sum_powerset_insert hi,corner, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t ht
  have hn := Finset.notMem_mono (Finset.mem_powerset.mp ht) hi
  have hb : bits (insert i t) = Pi.single i 1 + bits t := by simp [bits,hn]
  have tab : ∀ a b : F, a+b=b-a := by decide
  rw [hb,show x + (Pi.single i 1 + bits t) = x + bits t + Pi.single i 1 by abel]
  exact tab _ _

private theorem recover {m : ℕ} (s : Finset (Fin m)) (f : Word m → F) (x : Word m) :
    ∑ t ∈ s.powerset, corner f x t = f (x+bits s) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [corner,bits]
  | insert i s hi ih =>
    rw [Finset.sum_powerset_insert hi,ih]
    have new : ∑ t ∈ s.powerset, corner f x (insert i t) =
        ∑ t ∈ s.powerset, corner (diff (Pi.single i 1) f) x t := by
      apply Finset.sum_congr rfl; intro t ht
      exact corner_insert f x (Finset.notMem_mono (Finset.mem_powerset.mp ht) hi)
    rw [new,ih,diff,show bits (insert i s) = Pi.single i 1+bits s by simp [bits,hi],
      show x + (Pi.single i 1 + bits s) = x + bits s + Pi.single i 1 by abel]
    abel

private theorem corner_zero {m : ℕ} (r : ℕ) (f : Word m → F) (h : degreeLE r f)
    (x : Word m) (s : Finset (Fin m)) (hs : r < s.card) : corner f x s = 0 := by
  induction r generalizing f s with
  | zero =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
    rw [← Finset.insert_erase hi,corner_insert f x (Finset.notMem_erase _ _)]
    unfold corner
    exact Finset.sum_eq_zero fun t _ => h _ _
  | succ r ih =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    rw [← Finset.insert_erase hi,corner_insert f x (Finset.notMem_erase _ _)]
    apply ih _ (h _) _
    rw [Finset.card_erase_of_mem hi]; omega

/-- Möbius reconstruction gives an actual square-free ANF and bounds every used degree. -/
theorem anf_of_degree {m r : ℕ} {f : Word m → F} (h : degreeLE r f) :
    ∃ A : Finset (Finset (Fin m)), (∀ t ∈ A, t.card ≤ r) ∧
      ∀ x, f x = ∑ t ∈ A, mono t x := by
  let A := Finset.univ.filter (fun t : Finset (Fin m) => corner f 0 t ≠ 0)
  refine ⟨A,?_,?_⟩
  · intro t ht
    by_contra! hn
    exact (Finset.mem_filter.mp ht).2 (corner_zero r f h 0 t hn)
  · intro x
    let S := Finset.univ.filter (fun i => x i = 1)
    have bitsS : bits S = x := by
      funext i
      have tab : ∀ b : F, b ≠ 1 → b=0 := by decide
      by_cases hi : x i=1 <;> simp [bits,Finset.sum_apply,Pi.single_apply,S,hi,ite_eq_right_iff,tab, *]
    have he := recover S f 0
    rw [bitsS,zero_add] at he
    rw [← he]
    have pw : S.powerset = Finset.univ.filter (fun t : Finset (Fin m) => t ⊆ S) := by ext; simp
    rw [pw, Finset.sum_filter, show A = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro t _
    have hm : (∀ i ∈ t, x i = 1) ↔ t ⊆ S := by simp [Finset.subset_iff, S]
    simp only [mono, if_congr hm rfl rfl]
    by_cases hs : t ⊆ S <;> by_cases hc : corner f 0 t = 0 <;> simp [hc, hs]
    exact (by decide : ∀ b : F, b ≠ 0 → b=1) _ hc

theorem cubic_mass_dvd {f : Word 8 → F} (h : degreeLE 3 f) : 4 ∣ mass f := by
  obtain ⟨A,hd,he⟩ := anf_of_degree h
  rw [funext he]; exact rm38_dvd A hd

theorem degree_precomp {G H : Type*} [AddCommGroup G] [AddCommGroup H] (r : ℕ) (L : G →+ H)
    (f : H → F) (h : degreeLE r f) : degreeLE r (f ∘ L) := by
  induction r generalizing f with
  | zero => intro a x; simpa [diff] using h (L a) (L x)
  | succ r ih =>
    intro a
    have ident : diff a (f ∘ L) = diff (L a) f ∘ L := by funext x; simp [diff]
    rw [ident]; exact ih _ (h _)

end CodeArithmetic
