import Binary60.Periods

namespace Binary60
open BinaryBasics CodeArithmetic
/-- The low-weight period assertion on eight independent binary variables. -/
def W8 : Prop := ∀ f : Word 8 → F, degreeLE 3 f → 0 < mass f → mass f < 64 →
  HasPeriods f 5 ∨ (mass f = 48 ∧ HasPeriods f 3) ∨ (mass f = 56 ∧ HasPeriods f 1)

end Binary60
