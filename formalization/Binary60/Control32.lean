import Binary58.Statement
import CodeArithmetic.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Binary60.Control32
open Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators

-- Column j stores its seven row entries in bits 0 through 6.
-- CodeTables [32,7,14], HY2: shorten the published [33,8,14] matrix at site 33.
-- Clear that site in rows 2 through 8 with row 1, then delete it.
-- https://www.codetables.de/BKLC/BKLC.php?q=2&n=32&k=7
private def columns : Array Nat :=
  #[42, 1, 2, 41, 4, 8, 16, 32, 64, 76, 79, 127, 82, 121, 81, 109, 96, 119, 116, 99, 114, 126, 90, 106, 54, 6, 57, 53, 23, 60, 27, 39]

private def entry (i : Fin 7) (j : Fin 32) : F :=
  if (columns[j.val]!).testBit i.val then 1 else 0

private def encode : Word 7 →ₗ[F] Word 32 where
  toFun x j := ∑ i, x i * entry i j
  map_add' x y := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext j; simp [← Finset.mul_sum, mul_assoc]

-- One fixed matrix only. Each of the 127 nonzero message sums is checked.
set_option maxRecDepth 131072 in
set_option maxHeartbeats 16000000 in
private theorem messageBound :
    ∀ a b c d e f g : F, ![a,b,c,d,e,f,g] ≠ (0 : Word 7) →
      14 ≤ hammingNorm (encode ![a,b,c,d,e,f,g]) := by decide

private theorem weightBound (x : Word 7) (hx : x ≠ 0) : 14 ≤ hammingNorm (encode x) := by
  have he : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] = x := by ext i; fin_cases i <;> rfl
  simpa only [he] using messageBound (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (he ▸ hx)

theorem exists32 : ∃ C : Submodule (ZMod 2) (Fin 32 → ZMod 2),
    Module.finrank (ZMod 2) C = 7 ∧ ∀ x ∈ C, x ≠ 0 → 14 ≤ hammingNorm x := by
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

/-- The first generator row attains the bound, so the constructed distance is exactly 14. -/
theorem has_word_14 : ∃ x ∈ encode.range, hammingNorm x = 14 := by
  let m : Word 7 := ![1,0,0,0,0,0,0]
  exact ⟨encode m, ⟨m,rfl⟩, by decide⟩

theorem not_noCode32 : ¬ NoCode 32 7 14 := fun h => h exists32
#print axioms not_noCode32
end Binary60.Control32
