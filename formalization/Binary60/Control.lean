import Binary58.Statement
import CodeArithmetic.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Binary60.Control
open BinaryBasics CodeArithmetic
open scoped BigOperators

-- Column j stores its eight row entries in bits 0 through 7.
-- CodeTables, the [61,8,28] construction by parity extension of Said's [60,8,27] code over GF(2).
private def columns : Array Nat :=
  #[1, 2, 4, 8, 16, 32, 64, 128, 13, 23, 25, 26, 35, 37, 49, 59, 61, 69, 71, 73, 77, 79, 81, 90, 91, 92, 99, 100, 111, 112, 115, 117, 119, 123, 133, 143, 147, 152, 155, 173, 174, 177, 191, 195, 197, 203, 204, 206, 208, 209, 215, 226, 229, 231, 233, 236, 243, 249, 250, 253, 230]

private def entry (i : Fin 8) (j : Fin 61) : F :=
  if (columns[j.val]!).testBit i.val then 1 else 0

private def encode : Word 8 →ₗ[F] Word 61 where
  toFun x j := ∑ i, x i * entry i j
  map_add' x y := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext j; simp [← Finset.mul_sum, mul_assoc]

-- One fixed matrix only. Each of the 255 nonzero message sums is checked.
set_option maxRecDepth 131072 in
set_option maxHeartbeats 16000000 in
private theorem messageBound :
    ∀ a b c d e f g h : F, ![a,b,c,d,e,f,g,h] ≠ (0 : Word 8) →
      28 ≤ hammingNorm (encode ![a,b,c,d,e,f,g,h]) := by decide

private theorem weightBound (x : Word 8) (hx : x ≠ 0) : 28 ≤ hammingNorm (encode x) := by
  have he : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] = x := by ext i; fin_cases i <;> rfl
  simpa only [he] using messageBound (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (he ▸ hx)

private theorem parameters : Module.finrank F encode.range = 8 ∧
    ∀ x ∈ encode.range, x ≠ 0 → 28 ≤ hammingNorm x := by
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
  constructor
  · have h := encode.finrank_range_add_finrank_ker
    rw [hk] at h
    simpa [Word, F, Module.finrank_pi] using h
  · rintro y ⟨x,rfl⟩ hn
    exact weightBound x (fun h => hn (h ▸ map_zero encode))

theorem exists61 : ∃ C : Submodule (ZMod 2) (Fin 61 → ZMod 2),
    Module.finrank (ZMod 2) C = 8 ∧ ∀ x ∈ C, x ≠ 0 → 28 ≤ hammingNorm x :=
  ⟨encode.range, parameters⟩

/-- The last generator row attains the bound, so the constructed distance is exactly 28. -/
theorem has_word_28 : ∃ x ∈ encode.range, hammingNorm x = 28 := by
  let m : Word 8 := ![0,0,0,0,0,0,0,1]
  exact ⟨encode m, ⟨m,rfl⟩, by decide⟩

/-- The parameters and attainment belong to one and the same code. -/
theorem exists61_exact : ∃ C : Submodule (ZMod 2) (Fin 61 → ZMod 2),
    Module.finrank (ZMod 2) C = 8 ∧ (∀ x ∈ C, x ≠ 0 → 28 ≤ hammingNorm x) ∧
      ∃ y ∈ C, hammingNorm y = 28 :=
  ⟨encode.range, parameters.1, parameters.2, has_word_28⟩

theorem not_noCode61 : ¬ Binary58.NoCode 61 8 28 := fun h => h exists61
#print axioms not_noCode61
end Binary60.Control
