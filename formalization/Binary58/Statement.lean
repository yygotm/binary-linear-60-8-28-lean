import BinaryBasics.Basic

namespace Binary58
abbrev NoCode (n k d : ℕ) : Prop :=
  ¬ ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
    Module.finrank (ZMod 2) C = k ∧
    ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x
end Binary58
