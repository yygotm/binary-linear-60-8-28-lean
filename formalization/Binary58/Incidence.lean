import Binary58.Characters
import Binary58.Transforms
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

def lincol {n : ℕ} (C : BinaryCode n) (i : Fin n) : C →ₗ[F] F where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem fiber_bound {n k d : ℕ} {C : BinaryCode n} (hk : rank C=k+1)
    (hd : HasMinDistanceAtLeast C d) (f : C →ₗ[F] F) (hf : f≠0)
    (hfiber : (Finset.univ.filter fun i => lincol C i=f).Nonempty) :
    (Finset.univ.filter fun i => lincol C i=f).card + g k d ≤ effective C := by
  classical
  let t := Finset.univ.filter fun i => lincol C i=f
  let z := Finset.univ \ active C
  obtain ⟨i,hi⟩ := hfiber
  have hif := (Finset.mem_filter.mp hi).2
  have ht (j) (hj : j∈t) : j∈active C := by
    have hjf := (Finset.mem_filter.mp hj).2
    by_contra hn
    apply hf
    ext x
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,by
      change lincol C j x ≠ 0
      rwa [hjf]⟩)
  have dis : Disjoint z t := Finset.disjoint_left.mpr (fun j hz hj =>
    (Finset.mem_sdiff.mp hz).2 (ht j hj))
  have hh := shorten_bound hk hd {i} (z ∪ t) (by
    intro x j hj
    obtain ⟨hx,hs⟩ := mem_shorten.mp x.property
    rcases Finset.mem_union.mp hj with hz | htj
    · by_contra h
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x.val,hx⟩,h⟩)
    · have hjf := (Finset.mem_filter.mp htj).2
      have eq := DFunLike.congr_fun (hjf.trans hif.symm) (⟨x.val,hx⟩ : C)
      exact eq.trans (hs i (by simp)))
  rw [Finset.card_union_of_disjoint dis] at hh
  have hz : z.card = n-effective C := by simp [z,Finset.card_sdiff_of_subset (Finset.subset_univ _),active_card]
  change t.card + g k d ≤ _
  simp only [Finset.card_singleton,Nat.add_sub_cancel] at hh
  have := effective_le C
  omega

theorem max_weight {n k d : ℕ} {C : BinaryCode n} (hk : rank C=k+1)
    (hd : HasMinDistanceAtLeast C d) (x : C) :
    hammingNorm x.val ≤ 2^k*(effective C-g k d) := by
  classical
  let U := C →ₗ[F] F
  letI : Finite U := Finite.of_injective (fun f : U => (f : C → F)) DFunLike.coe_injective
  letI : Fintype U := Fintype.ofFinite _
  let t : Finset U := Finset.univ.filter (fun f => f x ≠ 0)
  let s := Finset.univ.filter (fun i => x.val i ≠ 0)
  let eval : U →+ F := { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hc : Fintype.card U = 2^(k+1) := by
    rw [Module.card_eq_pow_finrank (K:=F)]
    change Fintype.card F ^ Module.finrank F (Module.Dual F C) = _
    rw [Subspace.dual_finrank_eq,show Module.finrank F C=k+1 from hk]; rfl
  have hs : t.card ≤ 2^k := by
    have signSum := char_sum eval
    have split : (∑ f : U, sign (eval f)) = (Fintype.card U:ℤ)-2*t.card := by
      simp only [sign,t,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
      rw [show (Fintype.card U:ℤ) = ∑ _f : U, (1:ℤ) by simp, Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro f _
      change (if f x=0 then (1:ℤ) else -1) = 1-2*(if f x≠0 then 1 else 0)
      by_cases h : f x=0 <;> simp [h]
    rw [split,hc] at signSum
    have hpow : (0:ℤ) ≤ (2:ℤ)^(k+1) := by positivity
    have goal : (t.card:ℤ) ≤ ((2^k : ℕ):ℤ) := by
      rw [pow_succ] at signSum
      simp only [Nat.cast_mul, Nat.cast_ofNat] at signSum
      split_ifs at signSum <;> omega
    exact_mod_cast goal
  have maps : ∀ i ∈ s, lincol C i ∈ t := by intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have bound (f) (hf : f ∈ t) : (s.filter fun i => lincol C i=f).card ≤ effective C-g k d := by
    let u := Finset.univ.filter fun i => lincol C i=f
    by_cases hn : u.Nonempty
    · have nz : f ≠ 0 := by rintro rfl; exact (Finset.mem_filter.mp hf).2 rfl
      have hb := fiber_bound hk hd f nz hn
      have sub : (s.filter fun i => lincol C i=f) ⊆ u := Finset.filter_subset_filter _ (Finset.subset_univ s)
      exact (Finset.card_le_card sub).trans (by change u.card ≤ _; change u.card + _ ≤ _ at hb; omega)
    · have sub : (s.filter fun i => lincol C i=f) ⊆ u := Finset.filter_subset_filter _ (Finset.subset_univ s)
      rw [Finset.not_nonempty_iff_eq_empty.mp hn] at sub
      simp [Finset.subset_empty.mp sub]
  change s.card ≤ _
  calc
    s.card = _ := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _f ∈ t, (effective C-g k d) := Finset.sum_le_sum bound
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (effective C-g k d) hs

private theorem one_fiber {C : BinaryCode 58} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 28)
    (i j k : Fin 58) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (a : column C i = column C j) (b : column C i = column C k) : False := by
  have h := shorten_bound (k:=7) hk hd {i} {i,j,k} (by
    intro x p hp
    obtain ⟨hx,hs⟩ := mem_shorten.mp x.property
    have hi := hs i (by simp)
    have h1 := DFunLike.congr_fun a (⟨x.val,hx⟩ : C)
    have h2 := DFunLike.congr_fun b (⟨x.val,hx⟩ : C)
    change x.val i = x.val j at h1
    change x.val i = x.val k at h2
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> simp_all)
  norm_num [hij,hik,hjk,g] at h

set_option maxRecDepth 4096 in
theorem dup_le_one {C : BinaryCode 58} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 28) :
    dup C Finset.univ ≤ 1 := by
  unfold dup
  suffices (dupSet C Finset.univ).card ≤ 1 by exact_mod_cast this
  apply Finset.card_le_one.mpr
  rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl
  change (_,_) ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin 58 × Fin 58 => ij.1 < ij.2 ∧ column C ij.1 = column C ij.2) at hij hkl
  obtain ⟨hij,a⟩ := (Finset.mem_filter.mp hij).2
  obtain ⟨hkl,b⟩ := (Finset.mem_filter.mp hkl).2
  change i < j at hij
  change k < l at hkl
  change column C i = column C j at a
  change column C k = column C l at b
  by_cases e : column C i=column C k
  · have keep (u) (hu : column C i=column C u) : u=i ∨ u=j := by
      by_contra! hn
      exact one_fiber hk hd i j u (ne_of_lt hij) hn.1.symm hn.2.symm a hu
    rcases keep k e with h|h <;> rcases keep l (e.trans b) with h'|h' <;>
      apply Prod.ext <;> dsimp <;> omega
  · have ik : i≠k := fun h => e (h ▸ rfl)
    have il : i≠l := fun h => e ((h ▸ rfl : column C i=column C l).trans b.symm)
    have jk : j≠k := fun h => e (a.trans (h ▸ rfl))
    have jl : j≠l := fun h => e ((a.trans (h ▸ rfl : column C j=column C l)).trans b.symm)
    have h := shorten_bound (k:=7) hk hd {i,k} {i,j,k,l} (by
      intro x p hp
      obtain ⟨hx,hs⟩ := mem_shorten.mp x.property
      have hi := hs i (by simp)
      have hk' := hs k (by simp)
      have a' : x.val i=x.val j := DFunLike.congr_fun a (⟨x.val,hx⟩ : C)
      have b' : x.val k=x.val l := DFunLike.congr_fun b (⟨x.val,hx⟩ : C)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> simp_all)
    norm_num [ik,il,jk,jl,ne_of_lt hij,ne_of_lt hkl,g] at h

theorem no_outside_triple {C : BinaryCode 58} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 28)
    (hf : full C) (c : C) (heavy : 32 < hammingNorm c.val) : noTriple C (outside c.val) := by
  intro i hi j hj k hk' rel
  have eq (x : C) : x.val i+x.val j+x.val k=0 := DFunLike.congr_fun rel x
  have cancel (a b : F) : a+a+b=0 → b=0 := by revert a b; decide
  have ij : i≠j := by
    rintro rfl; apply hf k; ext x; exact cancel _ _ (eq x)
  have ik : i≠k := by
    rintro rfl; apply hf j; ext x; change x.val _=0; exact cancel (x.val i) _ (by simpa only [add_comm,add_assoc,add_left_comm] using eq x)
  have jk : j≠k := by
    rintro rfl; apply hf i; ext x; change x.val _=0; exact cancel (x.val j) _ (by simpa only [add_comm,add_assoc,add_left_comm] using eq x)
  let E := shorten C {i,j}
  have he : effective E+3 ≤ 58 := by
    have hh := effective_away (C:=E) {i,j,k} (by
      intro x p hp
      obtain ⟨hx,hs⟩ := mem_shorten.mp x.property
      have hi' := hs i (by simp)
      have hj' := hs j (by simp)
      have hrel := eq (⟨x.val,hx⟩ : C)
      change x.val i+x.val j+x.val k=0 at hrel
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp_all)
    simpa [ij,ik,jk] using hh
  have hr : rank E = 5 := by
    have lo := rank_shorten C {i,j}
    change rank C ≤ rank E + _ at lo
    simp [ij,hk] at lo
    by_contra hn
    have hg := griesmer E 28 (distance_shorten hd _)
    have hh := g_mono_rank 28 (show 6 ≤ rank E by omega)
    change g (rank E) 28 ≤ _ at hg
    norm_num [g] at hh
    omega
  have cm : c.val ∈ E := mem_shorten.mpr ⟨c.property,by
    intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_filter.mp hj).2⟩
  have upper := max_weight (k:=4) hr (distance_shorten hd _) (⟨c.val,cm⟩ : E)
  change hammingNorm c.val ≤ 2^4 * (effective E-g 4 28) at upper
  norm_num [g] at upper
  omega
end Binary58
