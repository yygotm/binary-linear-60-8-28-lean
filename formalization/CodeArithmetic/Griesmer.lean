import CodeArithmetic.Residual

open scoped BigOperators Classical
namespace CodeArithmetic
open BinaryBasics

noncomputable def effective {n : ℕ} (C : BinaryCode n) : ℕ :=
  ∑ i, if ∃ x : C, x.val i ≠ 0 then 1 else 0

theorem effective_le {n : ℕ} (C : BinaryCode n) : effective C ≤ n := by
  unfold effective
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> decide
    _ = n := by simp

theorem effective_residual {n : ℕ} {C : BinaryCode n} (c : C) :
    effective (puncture c.val C).range + hammingNorm c.val ≤ effective C := by
  classical
  simp only [effective, norm_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  by_cases hc : c.val i = 0
  · simp only [hc, ZMod.val_zero, Nat.add_zero]
    split_ifs with hr hp hp
    all_goals try decide
    exfalso
    obtain ⟨y,hy⟩ := hr
    obtain ⟨x,hx⟩ := y.property
    apply hp
    exact ⟨x, by simpa [← hx, puncture, hc] using hy⟩
  · have hr : ¬∃ y : (puncture c.val C).range, y.val i ≠ 0 := by
      rintro ⟨y,hy⟩
      obtain ⟨x,hx⟩ := y.property
      exact hy (by simp [← hx, puncture, hc])
    have hp : ∃ x : C, x.val i ≠ 0 := ⟨c,hc⟩
    simp only [if_neg hr, if_pos hp, Nat.zero_add]
    have h := (c.val i).val_lt
    omega

theorem minword {n : ℕ} {C : BinaryCode n} (hk : 0 < Module.finrank F C) :
    ∃ c : C, c ≠ 0 ∧ HasMinDistanceAtLeast C (hammingNorm c.val) := by
  classical
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hk
  have ex : ∃ m : ℕ, ∃ c : C, c ≠ 0 ∧ hammingNorm c.val = m := ⟨_,x,hx,rfl⟩
  obtain ⟨c,hc,hw⟩ := Nat.find_spec ex
  refine ⟨c,hc,?_⟩
  intro y hy hne
  rw [hw]
  exact Nat.find_min' ex ⟨⟨y,hy⟩, fun e => hne (congrArg Subtype.val e), rfl⟩

def g : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, d => d + g k ((d+1)/2)

theorem g_mono {a b : ℕ} (hab : a ≤ b) (k : ℕ) : g k a ≤ g k b := by
  induction k generalizing a b with
  | zero => simp [g]
  | succ k ih =>
    simp only [g]
    exact Nat.add_le_add hab (ih (by omega))

theorem griesmer {n : ℕ} (C : BinaryCode n) (d : ℕ) (hd : HasMinDistanceAtLeast C d) :
    g (Module.finrank F C) d ≤ effective C := by
  generalize hk : Module.finrank F C = k
  induction k generalizing C d with
  | zero => simp [g]
  | succ k ih =>
    obtain ⟨c,hc,hm⟩ := minword (C := C) (by omega)
    have hc0 : c.val ≠ 0 := fun e => hc (Subtype.ext e)
    have hdw := hd c.val c.property hc0
    have hp : 0 < hammingNorm c.val := Nat.pos_of_ne_zero (fun e => hc0 (hammingNorm_eq_zero.mp e))
    have hk' := residual_dimension hm c hc (by omega)
    have hr := residual_distance hm c
    have he := effective_residual c
    have hceil : hammingNorm c.val - hammingNorm c.val / 2 = (hammingNorm c.val + 1)/2 := by omega
    rw [hceil] at hr
    have hrec := ih _ _ hr (by omega)
    have hmon := g_mono (k := k) (a := (d+1)/2) (b := (hammingNorm c.val+1)/2) (by omega)
    simp only [g]; omega

end CodeArithmetic
