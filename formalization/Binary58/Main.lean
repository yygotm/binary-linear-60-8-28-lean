import Binary58.Length57
import Binary58.PairData

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem no58full {C : BinaryCode 58} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 28)
    (hf : full C) (four : ∀ x : C, 4 ∣ hammingNorm x.val) : False := by
  let D := dup C Finset.univ
  have hD : D = 0 ∨ D = 1 := by
    have lo := dup_nonneg C Finset.univ
    have hi := dup_le_one hk hd
    dsimp [D]; omega
  have support := weights58 hk hd hf four (dup_le_one hk hd)
  obtain ⟨hn,h₁,h₂,h₃,_⟩ := shifted58 hk hf four support
  have test (i : ℕ) (hi : 2 ≤ i ∧ i ≤ 5) (hp : 0 < A C i) :
      PairData D (halfLines C) i (A C 1) (A C 2) (A C 3) (A C 4) (A C 5) := by
    obtain ⟨c,hc⟩ := count_pos.mp (show 0 < wordCount C (28+4*i) by exact_mod_cast hp)
    have he := weight_eq (four c)
    have eq : excess c.val = i := by omega
    have bound : 2 ≤ excess c.val ∧ excess c.val ≤ 5 := by omega
    simpa only [eq] using pair_data_of_word hk hd hf four support c bound
  have hp (i : ℕ) : 0≤A C i := Int.natCast_nonneg _
  exact noIntegerProfile hD ⟨hn,hp 1,hp 2,hp 3,hp 4,hp 5⟩ h₁ h₂ h₃
    ⟨test 2 (by decide),test 3 (by decide),test 4 (by decide),test 5 (by decide)⟩

/-- Appendix A. Zero columns and repeated columns are allowed in the input. -/
theorem noCode58 :
    ¬ ∃ C : Submodule (ZMod 2) (Fin 58 → ZMod 2),
      Module.finrank (ZMod 2) C = 7 ∧
      ∀ x : Fin 58 → ZMod 2, x ∈ C → x ≠ 0 → 28 ≤ hammingNorm x := by
  rintro ⟨C,hk,hd⟩
  obtain ⟨E,he,hed,ee⟩ := make_even (d:=14) C 0 hd (by decide)
  have er : rank E=7 := he.trans hk
  have lo := griesmer E 28 hed
  change g (rank E) 28 ≤ _ at lo
  rw [er] at lo
  norm_num [g] at lo
  have hi := effective_le E
  let R := (compressMap E).range
  have rr : rank R = 7 := (LinearMap.finrank_range_of_inj (compress_injective E)).trans er
  have rd : HasMinDistanceAtLeast R 28 := compress_distance hed
  have rf : full R := compress_full E
  have re (x : R) : 2 ∣ hammingNorm x.val := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy,compress_weight]
    exact ee y
  have four := four_divisible rr rd hi rf re
  have existsFull : ∃ X : BinaryCode (effective E),
      rank X=7 ∧ HasMinDistanceAtLeast X 28 ∧ full X ∧ ∀ x:X, 4 ∣ hammingNorm x.val :=
    ⟨R,rr,rd,rf,four⟩
  rcases (show effective E=57 ∨ effective E=58 by omega) with h|h <;> rw [h] at existsFull
  · obtain ⟨X,r,d,f,v⟩ := existsFull; exact no57full r d f v
  · obtain ⟨X,r,d,f,v⟩ := existsFull; exact no58full r d f v
private def padOne {n : ℕ} : Word n →ₗ[F] Word (n+1) where
  toFun x := Fin.cons 0 x
  map_add' _ _ := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' _ _ := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem pad_exists {n k d : ℕ}
    (ex : ∃ C : BinaryCode n, rank C=k ∧ HasMinDistanceAtLeast C d) :
    ∃ C : BinaryCode (n+1), rank C=k ∧ HasMinDistanceAtLeast C d := by
  obtain ⟨C,hk,hd⟩ := ex
  let f := (padOne (n:=n)).comp C.subtype
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext (fun j => congrFun he j.succ))
  refine ⟨f.range,(LinearMap.finrank_range_of_inj hi).trans hk,?_⟩
  rintro _ ⟨x,rfl⟩ hn
  have lo := hd _ x.property (fun h => hn ((show x=0 from Subtype.ext h) ▸ map_zero f))
  change d ≤ hammingNorm (padOne x.val)
  rw [norm_eq_sum,Fin.sum_univ_succ]
  change d ≤ (0: F).val + ∑ j, (x.val j).val
  simpa only [ZMod.val_zero,zero_add,← norm_eq_sum] using lo

/-- Padding with zero coordinates gives the lower bound on the shortest length. -/
theorem length_lower_bound {n : ℕ} (C : BinaryCode n) (hk : rank C=7)
    (hd : HasMinDistanceAtLeast C 28) : 59 ≤ n := by
  by_contra! h
  have hle : n ≤ 58 := by omega
  have ex : ∃ X : BinaryCode n, rank X=7 ∧ HasMinDistanceAtLeast X 28 := ⟨C,hk,hd⟩
  have up : ∀ m ≥ n, ∃ X : BinaryCode m, rank X=7 ∧ HasMinDistanceAtLeast X 28 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ex
    | succ i hi ih => exact pad_exists ih
  exact noCode58 (up 58 hle)
end Binary58
