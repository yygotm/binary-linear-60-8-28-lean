import CodeArithmetic.Griesmer
import CodeArithmetic.Moments

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

-- Removing identically zero positions, with the evaluation map retained.
noncomputable def active {n : ℕ} (C : BinaryCode n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ x : C, x.val i ≠ 0

theorem active_card {n : ℕ} (C : BinaryCode n) : (active C).card = effective C := by
  simp only [active, effective, Finset.card_filter]

noncomputable def siteEquiv {n : ℕ} (C : BinaryCode n) : (active C) ≃ Fin (effective C) :=
  Fintype.equivFinOfCardEq (by simpa using active_card C)

noncomputable def compressMap {n : ℕ} (C : BinaryCode n) : C →ₗ[F] Word (effective C) where
  toFun x j := x.val ((siteEquiv C).symm j).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compress_weight {n : ℕ} (C : BinaryCode n) (x : C) :
    hammingNorm (compressMap C x) = hammingNorm x.val := by
  classical
  rw [norm_eq_sum, norm_eq_sum]
  calc
    _ = ∑ i : active C, (x.val i.val).val :=
      Equiv.sum_comp (siteEquiv C).symm (fun i => (x.val i.val).val)
    _ = ∑ i ∈ active C, (x.val i).val := by
      rw [Finset.sum_subtype (active C) (fun _ => Iff.rfl)]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      have hi : x.val i = 0 := by
        by_contra hn
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hn⟩)
      simp [hi]

theorem compress_injective {n : ℕ} (C : BinaryCode n) : Function.Injective (compressMap C) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr 
  intro x hx
  apply Subtype.ext
  apply hammingNorm_eq_zero.mp
  rw [← compress_weight, hx, hammingNorm_zero]

theorem compress_full {n : ℕ} (C : BinaryCode n) : full (compressMap C).range := by
  intro j hj
  have hi := ((siteEquiv C).symm j).property
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hi).2
  let y : (compressMap C).range := ⟨compressMap C x,x,rfl⟩
  exact hx (DFunLike.congr_fun hj y)

theorem compress_distance {n d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d) :
    HasMinDistanceAtLeast (compressMap C).range d := by
  rintro _ ⟨x,rfl⟩ h
  rw [compress_weight]
  apply hd _ x.property
  intro hx
  have : x = 0 := Subtype.ext hx
  exact h (this ▸ map_zero _)

-- Appending a parity symbol works also when the input contains zero columns.
def extendParity {n : ℕ} : Word n →ₗ[F] Word (n+1) where
  toFun x := Fin.cons (∑ i, x i) x
  map_add' x y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Finset.sum_add_distrib]
  map_smul' r x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Finset.mul_sum]

theorem parityWeight {n : ℕ} (x : Word n) : (∑ i, x i) = (hammingNorm x : F) := by
  rw [norm_eq_sum, Nat.cast_sum]
  simp

theorem extend_weight {n : ℕ} (x : Word n) :
    hammingNorm (extendParity x) = hammingNorm x + hammingNorm x % 2 := by
  rw [norm_eq_sum, Fin.sum_univ_succ]
  change (∑ i, x i).val + (∑ j, (x j).val) = _
  rw [← norm_eq_sum, parityWeight, ZMod.val_natCast]
  omega

-- Zero out one site first; the parity position then replaces that site.
def eraseSite {n : ℕ} (j : Fin n) : Word n →ₗ[F] Word n where
  toFun x i := if i=j then 0 else x i
  map_add' _ _ := by ext i; by_cases h : i=j <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : i=j <;> simp [h]

def evenMap {n : ℕ} (j : Fin n) : Word n →ₗ[F] Word n where
  toFun x i := if i=j then ∑ k, eraseSite j x k else x i
  map_add' _ _ := by ext i; by_cases h : i=j <;> simp [h, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; by_cases h : i=j <;> simp [h, Finset.mul_sum]

theorem erase_weight {n : ℕ} (j : Fin n) (x : Word n) :
    hammingNorm (eraseSite j x) + (x j).val = hammingNorm x := by
  simp only [norm_eq_sum]
  have hj : (x j).val = ∑ i : Fin n, (if i=j then (x i).val else 0) := by simp
  conv_lhs => rhs; rw [hj]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=j <;> simp [hi, eraseSite]

theorem even_weight_eq {n : ℕ} (j : Fin n) (x : Word n) :
    hammingNorm (evenMap j x) = hammingNorm (eraseSite j x) + hammingNorm (eraseSite j x) % 2 := by
  let z := eraseSite j x
  have hv : (∑ k, z k).val = hammingNorm z % 2 := by rw [parityWeight, ZMod.val_natCast]
  have hh : hammingNorm (evenMap j x) = hammingNorm z + (∑ k, z k).val := by
    rw [norm_eq_sum, norm_eq_sum]
    have hj : (∑ k, z k).val = ∑ i : Fin n, (if i=j then (∑ k, z k).val else 0) := by simp
    conv_rhs => rhs; rw [hj]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i=j <;> simp [hi,evenMap,z,eraseSite]
  exact hh.trans (congrArg (hammingNorm z + ·) hv)

theorem make_even {n d : ℕ} (C : BinaryCode n) (j : Fin n) (hd : HasMinDistanceAtLeast C (2*d))
    (hp : 0 < d) :
    ∃ E : BinaryCode n, Module.finrank F E = Module.finrank F C ∧
      HasMinDistanceAtLeast E (2*d) ∧ ∀ x : E, 2 ∣ hammingNorm x.val := by
  let f := (evenMap j).comp C.subtype
  have low (x : C) (hx : x ≠ 0) : 2*d ≤ hammingNorm (f x) := by
    have h := hd _ x.property (fun he => hx (Subtype.ext he))
    have a := erase_weight j x.val
    have b := (x.val j).val_lt
    change 2*d ≤ hammingNorm (evenMap j x.val)
    rw [even_weight_eq]
    change (x.val j).val < 2 at b
    omega
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have h := low x hn
    rw [hx,hammingNorm_zero] at h
    omega
  refine ⟨f.range,LinearMap.finrank_range_of_inj hinj,?_,?_⟩
  · rintro y ⟨x,rfl⟩ hx
    exact low x (fun h => hx (h ▸ map_zero _))
  · rintro ⟨_,x,rfl⟩
    change 2 ∣ hammingNorm (evenMap j x.val)
    rw [even_weight_eq]
    omega
end Binary58
