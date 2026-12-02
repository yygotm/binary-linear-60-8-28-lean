import Binary60.W8Proof
import Binary60.D14

namespace Binary60
/-- All sixty positions are counted, including any zero or repeated coordinates. -/
theorem noCode60_unconditional : Binary58.NoCode 60 8 28 :=
  noCode60_weak d14_proved w8_proved

end Binary60
