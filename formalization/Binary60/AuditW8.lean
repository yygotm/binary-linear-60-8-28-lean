import Binary60.Unconditional
import Binary60.W8Examples

namespace Binary60.AuditW8
open BinaryBasics CodeArithmetic

/-- Independent literal statement, including zero and repeated sites. -/
theorem expanded : ¬ ∃ C : Submodule (ZMod 2) (Fin 60 → ZMod 2),
    Module.finrank (ZMod 2) C = 8 ∧
    ∀ x : Fin 60 → ZMod 2, x ∈ C → x ≠ 0 → 28 ≤ hammingNorm x :=
  Binary60.noCode60_unconditional

#print Binary60.W8
#check @Binary60.w8_proved
#print axioms Binary60.w8_proved
#check @Binary60.cubic_weights6
#print axioms Binary60.cubic_weights6
#check @Binary60.noCode60_unconditional
#print axioms Binary60.noCode60_unconditional
#check @expanded
#print axioms expanded

theorem period_witness (μ s w : ℕ)
    (row : (μ=1 ∧ s=5 ∧ w=32) ∨ (μ=2 ∧ s=3 ∧ w=48) ∨ (μ=3 ∧ s=1 ∧ w=56)) :
    ∃ f : Word 8→F, degreeLE 3 f ∧ 0<mass f ∧ mass f<64 ∧ mass f=w ∧ HasPeriods f s ∧
      ∃ h : 2*μ+1≤8, f=pairedForm μ h := by
  have h : 2*μ+1≤8 := by omega
  obtain ⟨d,cases⟩ := paired8_examples μ h (by omega)
  refine ⟨pairedForm μ h,d,?_,?_,?_,?_,⟨h,rfl⟩⟩
  all_goals rcases cases with c|c|c <;> rcases c with ⟨cm,cw,cp⟩ <;> first | omega | convert cp using 1 <;> omega

#check @period_witness
#print axioms period_witness
#check @Binary60.paired8_maximal
#print axioms Binary60.paired8_maximal
#check @Binary60.boundary8_check
#print axioms Binary60.boundary8_check

example := period_witness 1 5 32 (Or.inl ⟨rfl,rfl,rfl⟩)
example := period_witness 2 3 48 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
example := period_witness 3 1 56 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))

end Binary60.AuditW8
