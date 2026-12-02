import Binary60.W8Normal
import Binary60.W8Higher

namespace Binary60
open BinaryBasics CodeArithmetic

/-- The eight-variable period theorem, independently of any code. -/
theorem w8_proved : W8 := by
  intro f d pos low
  obtain ⟨e,o,q,b,dq,db,form⟩ := Low.normal_form d pos low
  have eq := Low.normal_mass e o form
  have result := Low.model_result dq db (eq ▸ low)
  rcases result with h|⟨m,h⟩|⟨m,h⟩
  · exact Or.inl (Low.normal_period e o form h)
  · exact Or.inr (Or.inl ⟨eq.trans m,Low.normal_period e o form h⟩)
  · exact Or.inr (Or.inr ⟨eq.trans m,Low.normal_period e o form h⟩)

theorem cubic_weights6 (f : Word 6 → F) (d : degreeLE 3 f) (hp : 0<mass f) (hw : mass f<16) :
    mass f ∈ ({8,12,14} : Finset ℕ) := weights6_of_W8 w8_proved f d hp hw

end Binary60
