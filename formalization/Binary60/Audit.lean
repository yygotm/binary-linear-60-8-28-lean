import Binary60.Main
import Binary60.Control

namespace Binary60.Audit

/-- Definitionally identical to the statement in coordinates, with no
assumption on the zero columns or proportional columns. -/
theorem expanded (d14 : D14) (kt : KT) :
    ¬ ∃ C : Submodule (ZMod 2) (Fin 60 → ZMod 2),
      Module.finrank (ZMod 2) C = 8 ∧
      ∀ x : Fin 60 → ZMod 2, x ∈ C → x ≠ 0 → 28 ≤ hammingNorm x :=
  noCode60 d14 kt

example : ConditionalClaim ↔
    (D14 → KT → ¬ ∃ C : Submodule (ZMod 2) (Fin 60 → ZMod 2),
      Module.finrank (ZMod 2) C=8 ∧
      ∀ x : Fin 60 → ZMod 2, x∈C → x≠0 → 28≤hammingNorm x) := Iff.rfl

#check @Binary60.noCode60
#check @expanded
#print Binary60.D14
#print Binary60.KT
#print axioms Binary60.noCode60
#print axioms expanded
#check Binary60.kt_example
#print axioms Binary60.kt_example
#check Binary60.Control.exists61
#check Binary60.Control.exists61_exact
#print axioms Binary60.Control.exists61_exact
#check Binary60.Control.not_noCode61
#print axioms Binary60.Control.exists61
#print axioms Binary60.Control.has_word_28
#print axioms Binary60.Control.not_noCode61
end Binary60.Audit
