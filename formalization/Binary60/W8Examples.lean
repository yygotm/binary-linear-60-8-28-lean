import Binary60.W8Input
namespace Binary60
open CodeArithmetic BinaryBasics
open scoped BigOperators

set_option maxRecDepth 16384 in
theorem paired8_examples (μ : ℕ) (h : 2*μ+1≤8) (a : 1≤μ) :
    degreeLE 3 (pairedForm (m:=8) μ h) ∧
    ((μ=1 ∧ mass (pairedForm μ h)=32 ∧ HasPeriods (pairedForm μ h) 5) ∨
     (μ=2 ∧ mass (pairedForm μ h)=48 ∧ HasPeriods (pairedForm μ h) 3) ∨
     (μ=3 ∧ mass (pairedForm μ h)=56 ∧ HasPeriods (pairedForm μ h) 1)) := by
  have per (s : ℕ) (hs : s≤8) (he : 2*μ+1≤8-s) : HasPeriods (pairedForm μ h) s :=
    ⟨tailMap s hs,tail_injective s hs,paired_period _ he⟩
  have deg : degreeLE 3 (pairedForm μ h) := by
    intro u v w z x
    rcases (show μ=1 ∨ μ=2 ∨ μ=3 by omega) with rfl|rfl|rfl <;>
      simp only [diff,pairedForm,Pi.add_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> ring
  refine ⟨deg,?_⟩
  rcases (show μ=1 ∨ μ=2 ∨ μ=3 by omega) with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,(by decide : mass (pairedForm (m:=8) 1 (by decide))=32),per 5 (by decide) (by decide)⟩
  · exact Or.inr (Or.inl ⟨rfl,(by decide : mass (pairedForm (m:=8) 2 (by decide))=48),per 3 (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨rfl,(by decide : mass (pairedForm (m:=8) 3 (by decide))=56),per 1 (by decide) (by decide)⟩)

def boundary8 (x : Word 8) : F := x 0*x 1

set_option maxRecDepth 16384 in
theorem boundary8_check : degreeLE 2 boundary8 ∧ mass boundary8=64 ∧ ¬ mass boundary8<64 := by
  have sz : mass boundary8=64 := by decide
  refine ⟨?_,sz,by omega⟩
  intro a b c x; simp only [diff,boundary8,Pi.add_apply]; ring

/-- Probe translations only on the origin, the basis, and selected basis pairs.
For the three specified functions this already bounds the entire period space. -/
private def probeSites : List (Word 8) :=
  let e (i : Fin 8) : Word 8 := fun j => if j=i then 1 else 0
  [0, e 1+e 2] ++ List.ofFn e ++ List.ofFn (fun i : Fin 8 => e 0+e i)

private def probeCandidates (f : Word 8 → F) : Finset (Word 8) :=
  Finset.univ.filter fun u => probeSites.all (fun x => decide (f (x+u)=f x)) = true

private theorem probe_bound {f : Word 8→F} {r : ℕ} (hr : HasPeriods f r) :
    2^r ≤ (probeCandidates f).card := by
  obtain ⟨L,inj,per⟩ := hr
  let embed (u : Word r) : ↥(probeCandidates f) := ⟨L u, by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, List.all_eq_true.mpr (fun x _ => decide_eq_true (per x u))⟩⟩
  have hi : Function.Injective embed := fun _ _ eq => inj (congrArg Subtype.val eq)
  have size := Fintype.card_le_of_injective embed hi
  simpa only [Word,Fintype.card_fun,Fintype.card_fin,F,ZMod.card,Fintype.card_coe] using size

set_option maxRecDepth 32768 in
set_option maxHeartbeats 600000 in
/-- Exact upper bounds on the dimensions, for the three fixed witnesses. -/
theorem paired8_maximal :
    (∀ r, HasPeriods (pairedForm (m:=8) 1 (by decide)) r → r≤5) ∧
    (∀ r, HasPeriods (pairedForm (m:=8) 2 (by decide)) r → r≤3) ∧
    (∀ r, HasPeriods (pairedForm (m:=8) 3 (by decide)) r → r≤1) := by
  have h1 : (probeCandidates (pairedForm (m:=8) 1 (by decide))).card=32 := by decide
  have h2 : (probeCandidates (pairedForm (m:=8) 2 (by decide))).card=8 := by decide
  have h3 : (probeCandidates (pairedForm (m:=8) 3 (by decide))).card=2 := by decide
  refine ⟨?_,?_,?_⟩
  · intro r hr
    have h := probe_bound hr
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (h.trans h1.le : 2^r≤2^5)
  · intro r hr
    have h := probe_bound hr
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (h.trans h2.le : 2^r≤2^3)
  · intro r hr
    have h := probe_bound hr
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (h.trans h3.le : 2^r≤2^1)

end Binary60
