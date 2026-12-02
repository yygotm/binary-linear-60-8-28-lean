import Binary58.Main
import Binary58.Control
import Binary58.LineCount

-- The literal audit type is independent of the abbreviations in the proof.
example : ¬ ∃ C : Submodule (ZMod 2) (Fin 58 → ZMod 2),
    Module.finrank (ZMod 2) C = 7 ∧
    ∀ x : Fin 58 → ZMod 2, x ∈ C → x ≠ 0 → 28 ≤ hammingNorm x :=
  Binary58.noCode58

#check Binary58.noCode58
#print axioms Binary58.noCode58
#check Binary58.length_lower_bound
#print axioms Binary58.length_lower_bound
#print axioms Binary58.lineCount_eq_twice
#print axioms Binary58.noIntegerProfile
#check Binary58.globalCounts
#print axioms Binary58.globalCounts
#check Binary58.noLocalSurvivors
#print axioms Binary58.noLocalSurvivors
#check Binary58.Control.exists59
#print axioms Binary58.Control.has_word_28
#check Binary58.Control.not_noCode59
#print axioms Binary58.Control.not_noCode59

-- The length-59 control is proved without importing the length-58 theorem.
example : ¬ (¬ ∃ C : Submodule (ZMod 2) (Fin 59 → ZMod 2),
    Module.finrank (ZMod 2) C = 7 ∧
    ∀ x : Fin 59 → ZMod 2, x ∈ C → x ≠ 0 → 28 ≤ hammingNorm x) :=
  Binary58.Control.not_noCode59

example : ¬ ∃ C : Submodule (ZMod 2) (Fin 58 → ZMod 2),
    Module.finrank (ZMod 2) C = 7 ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 28 ≤ hammingDist x y := by
  rintro ⟨C,hk,hd⟩
  exact Binary58.noCode58 ⟨C,hk,(BinaryBasics.distance_iff (d:=28) C).2 hd⟩
