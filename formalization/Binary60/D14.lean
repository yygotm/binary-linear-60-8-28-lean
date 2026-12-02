import Binary60.D14Packing
import Binary60.Main

namespace Binary60
open Binary58 BinaryBasics CodeArithmetic

/-- No binary linear code on 31 positions has dimension 7 and minimum distance ≥ 14. -/
theorem d14_proved : D14 := by
  rintro ⟨C,hk,hd⟩
  obtain ⟨E,er,ed,even⟩ := make_even (d:=7) C 0 hd (by decide)
  have rk : rank E=7 := er.trans hk
  obtain ⟨_,_,dist⟩ := Distance14.profile rk ed even
  have many : 21 ≤ wordCount E 20 := by rcases dist with h|h <;> omega
  have upper := Distance14.packing rk ed even (by omega)
  omega

/-- This conditional theorem takes the Kasami–Tokura normal form as an argument. The unconditional theorem uses the weaker period statement W8 proved in this package. -/
theorem noCode60_of_KT (kt : KT) : Binary58.NoCode 60 8 28 :=
  noCode60 d14_proved kt

end Binary60
