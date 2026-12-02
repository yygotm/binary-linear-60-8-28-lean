import Binary58.Statement
import CodeArithmetic.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Binary58.Control
open BinaryBasics CodeArithmetic
open scoped BigOperators

-- Column j stores its seven row entries in bits 0 through 6.
-- CodeTables, construction Ja, [59,7,28] over GF(2).
private def columns : Array Nat :=
  #[1, 2, 4, 8, 14, 14, 14, 16, 22, 26, 17, 23, 27, 29, 3, 5, 9, 32, 38, 42, 44, 50, 52, 56, 62, 51, 53, 57, 33, 39, 43, 64, 73, 121, 104, 95, 88, 111, 103, 80, 87, 96, 70, 120, 127, 107, 85, 92, 67, 115, 122, 68, 76, 69, 114, 117, 109, 100, 90]

private def entry (i : Fin 7) (j : Fin 59) : F :=
  if (columns[j.val]!).testBit i.val then 1 else 0

private def encode : Word 7 →ₗ[F] Word 59 where
  toFun x j := ∑ i, x i * entry i j
  map_add' x y := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext j; simp [← Finset.mul_sum, mul_assoc]

-- One fixed matrix only. Each of the 127 nonzero message sums is checked.
set_option maxRecDepth 131072 in
set_option maxHeartbeats 16000000 in
private theorem messageBound :
    ∀ a b c d e f g : F, ![a,b,c,d,e,f,g] ≠ (0 : Word 7) →
      28 ≤ hammingNorm (encode ![a,b,c,d,e,f,g]) := by decide

private theorem weightBound (x : Word 7) (hx : x ≠ 0) : 28 ≤ hammingNorm (encode x) := by
  have he : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] = x := by ext i; fin_cases i <;> rfl
  simpa only [he] using messageBound (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (he ▸ hx)

theorem exists59 : ∃ C : Submodule (ZMod 2) (Fin 59 → ZMod 2),
    Module.finrank (ZMod 2) C = 7 ∧ ∀ x ∈ C, x ≠ 0 → 28 ≤ hammingNorm x := by
  have hk : LinearMap.ker encode = ⊥ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hx
      by_contra hn
      have h := weightBound x hn
      rw [hx] at h
      simpa using h
    · rintro rfl
      exact map_zero _
  refine ⟨encode.range, ?_, ?_⟩
  · have h := encode.finrank_range_add_finrank_ker
    rw [hk] at h
    simpa [Word, F, Module.finrank_pi] using h
  · rintro y ⟨x,rfl⟩ hn
    exact weightBound x (fun h => hn (h ▸ map_zero encode))

/-- The last generator row attains the bound, so the constructed distance is exactly 28. -/
theorem has_word_28 : ∃ x ∈ encode.range, hammingNorm x = 28 := by
  let m : Word 7 := ![0,0,0,0,0,0,1]
  exact ⟨encode m, ⟨m,rfl⟩, by decide⟩

theorem not_noCode59 : ¬ NoCode 59 7 28 := fun h => h exists59
#print axioms not_noCode59
end Binary58.Control
