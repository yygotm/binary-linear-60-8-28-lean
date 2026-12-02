import Binary58.Divisibility

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem no57full {C : BinaryCode 57} (hk : rank C = 7) (hd : HasMinDistanceAtLeast C 28)
    (hf : full C) (four : ∀ x : C, 4 ∣ hammingNorm x.val) : False := by
  let ws : Finset ℕ := {0,28,32,40,56}
  have support (x : C) : wt x.val ∈ ws := by
    by_cases hz : x=0
    · simp [ws,hz,wt]
    have low := hd _ x.property (fun e => hz (Subtype.ext e))
    have high := (weight_le_effective x).trans (effective_le C)
    have test : ∀ i : Fin 58, (28 ≤ i.val) → (4 ∣ i.val) →
        (i.val < 56 → g 6 (28 - i.val / 2) + i.val ≤ 57) →
        i.val ∈ ({0,28,32,40,56} : Finset ℕ) := by decide
    apply test ⟨_,Nat.lt_succ_of_le high⟩ low (four x)
    exact fun h => (residual_bound (k:=6) hk hd x hz h).trans (effective_le C)
  have hp := pairs_zero (unequal_columns (k:=6) hk hd (by decide))
  have m0 := count_total C ws support
  have m1 := first_moment hf
  have m2 := second_moment hf
  rw [sum_on_weights C ws support (fun w => (w:ℤ))] at m1
  rw [sum_on_weights C ws support (fun w => (w:ℤ)^2)] at m2
  have tab (f : ℕ → ℤ) : ∑ w ∈ ws, f w = f 0+f 28+f 32+f 40+f 56 := by simp [ws,add_assoc]
  rw [tab,hk] at m0
  change Module.finrank F C = 7 at hk
  rw [tab,hk] at m1
  rw [tab,hk,hp] at m2
  simp only [count_zero] at m0
  norm_num1 at m0 m1 m2
  omega
end Binary58
