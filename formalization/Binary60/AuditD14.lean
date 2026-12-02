import Binary60.D14
import Binary60.Control32

namespace Binary60.AuditD14

theorem expanded31 : ¬ ∃ C : Submodule (ZMod 2) (Fin 31 → ZMod 2),
    Module.finrank (ZMod 2) C = 7 ∧
      ∀ x ∈ C, x ≠ 0 → 14 ≤ hammingNorm x := d14_proved

theorem expanded60 (kt : KT) : ¬ ∃ C : Submodule (ZMod 2) (Fin 60 → ZMod 2),
    Module.finrank (ZMod 2) C = 8 ∧
      ∀ x ∈ C, x ≠ 0 → 28 ≤ hammingNorm x := noCode60_of_KT kt

#check @Binary60.d14_proved
#print axioms Binary60.d14_proved
#check @Binary60.noCode60_of_KT
#print axioms Binary60.noCode60_of_KT
#check @expanded31
#print axioms expanded31
#check @expanded60
#print axioms expanded60
#check Binary60.Control32.exists32
#print axioms Binary60.Control32.exists32
#check Binary60.Control32.has_word_14
#print axioms Binary60.Control32.has_word_14
#check Binary60.Control32.not_noCode32
#print axioms Binary60.Control32.not_noCode32

end Binary60.AuditD14
