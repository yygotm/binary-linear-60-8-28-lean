import Binary60.Divisibility
import CodeArithmetic.Anf

namespace Binary60.Low
open CodeArithmetic BinaryBasics
open scoped BigOperators Classical
variable {G : Type*} [AddCommGroup G]

theorem constDeg (r : ℕ) (c : F) : degreeLE r (fun _ : G => c) := by
  induction r generalizing c with
  | zero => intro a x; simp [diff]
  | succ r ih => intro a; change degreeLE r (fun _ : G => c-c); simpa using ih 0

theorem raiseDeg {r : ℕ} {f : G → F} (h : degreeLE r f) : degreeLE (r+1) f := by
  induction r generalizing f with
  | zero => intro a b x; change diff a f (x+b) - diff a f x = 0; rw [h a (x+b),h a x,sub_self]
  | succ r ih => intro a; exact ih (h a)

theorem monoDegBound {r s : ℕ} {f : G → F} (h : degreeLE r f) (le : r ≤ s) : degreeLE s f := by
  induction s, le using Nat.le_induction with
  | base => exact h
  | succ s _ ih => exact raiseDeg ih

theorem addDeg (r : ℕ) {f g : G → F} (hf : degreeLE r f) (hg : degreeLE r g) :
    degreeLE r (fun x => f x+g x) := by
  induction r generalizing f g with
  | zero => intro a x; simpa only [diff,sub_eq_zero] using congrArg₂ (·+·) (sub_eq_zero.mp (hf a x)) (sub_eq_zero.mp (hg a x))
  | succ r ih =>
    intro a
    have eq (a : G) : diff a (fun x => f x+g x) = fun x => diff a f x + diff a g x := by
      funext x; unfold diff; ring
    rw [eq]; exact ih (hf a) (hg a)

theorem sumDeg {ι : Type*} (r : ℕ) (S : Finset ι) (f : ι → G → F)
    (h : ∀ i∈S, degreeLE r (f i)) : degreeLE r (fun x => ∑ i∈S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using constDeg (G:=G) r 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact addDeg r (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem translateDeg (r : ℕ) (a : G) {f : G → F} (h : degreeLE r f) :
    degreeLE r (fun x => f (x+a)) := by
  induction r generalizing f with
  | zero => intro b x; simpa [diff,add_right_comm] using h b (x+a)
  | succ r ih =>
    intro b
    have eq : diff b (fun x => f (x+a)) = fun x => diff b f (x+a) := by funext x; simp [diff,add_right_comm]
    rw [eq]; exact ih (h b)

theorem mulDeg (r s : ℕ) {f g : G → F} (hf : degreeLE r f) (hg : degreeLE s g) :
    degreeLE (r+s) (fun x => f x*g x) := by
  match r,s with
  | 0,0 =>
    intro a x
    have h := sub_eq_zero.mp (hf a x)
    have k := sub_eq_zero.mp (hg a x)
    simp [diff,h,k]
  | r+1,0 =>
    intro a
    have eq : diff a (fun x => f x*g x) = fun x => diff a f x*g x := by
      funext x; simp only [diff,sub_eq_zero.mp (hg a x)]; ring
    rw [eq]; exact mulDeg r 0 (hf a) hg
  | 0,s+1 =>
    intro a
    have eq : diff a (fun x => f x*g x) = fun x => f x*diff a g x := by
      funext x; simp only [diff,sub_eq_zero.mp (hf a x)]; ring
    rw [eq]; exact mulDeg 0 s hf (hg a)
  | r+1,s+1 =>
    intro a
    have eq : diff a (fun x => f x*g x) = fun x => diff a f x*g (x+a)+f x*diff a g x := by
      funext x; unfold diff; ring
    rw [eq]
    apply addDeg
    · change degreeLE ((r+1)+s) _
      rw [show (r+1)+s=r+(s+1) by omega]
      exact mulDeg r (s+1) (hf a) (translateDeg _ a hg)
    · exact mulDeg (r+1) s hf (hg a)
termination_by r+s

theorem coordDeg {m : ℕ} (i : Fin m) : degreeLE 1 (fun x : Word m => x i) := by
  intro a b x; simp only [diff,Pi.add_apply]; abel

theorem bitCases (v : F) : v=0 ∨ v=1 := by
  have h := v.val_lt
  change v.val < 2 at h
  rcases (show v.val=0 ∨ v.val=1 by omega) with h|h
  · left; exact ZMod.val_injective 2 (h.trans (by rfl))
  · right; exact ZMod.val_injective 2 (h.trans (by rfl))

theorem monoDegree {m : ℕ} (s : Finset (Fin m)) : degreeLE s.card (mono s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show mono (∅ : Finset (Fin m)) = (fun _ => 1) by funext x; simp [mono]]
    exact constDeg 0 1
  | insert i s hi ih =>
    have eq : mono (insert i s) = fun x => x i*mono s x := by
      funext x
      rw [show insert i s = {i} ∪ s from rfl,← mono_mul]
      congr 1
      by_cases h : x i=1
      · simp [mono,h]
      · have z : x i=0 := (bitCases _).resolve_right h
        simp [mono,z]
    rw [Finset.card_insert_of_notMem hi,eq]
    simpa [Nat.add_comm] using mulDeg 1 s.card (coordDeg i) ih

theorem bit1 {a : F} (h : a≠0) : a=1 := (bitCases _).resolve_left h

def supp {α : Type*} [Fintype α] (f : α → F) : Finset α := Finset.univ.filter fun x => f x ≠ 0

theorem mem_supp {α : Type*} [Fintype α] {f : α → F} {x : α} :
    x ∈ supp f ↔ f x≠0 := by simp [supp]

theorem card_supp {α : Type*} [Fintype α] (f : α → F) : (supp f).card=mass f := by
  simp only [supp,Finset.card_filter,mass]
  apply Finset.sum_congr rfl; intro x _
  by_cases h : f x=0
  · simp [h]
  · rw [if_pos h,bit1 h]; rfl

theorem supp_eq {α : Type*} [Fintype α] {f g : α → F} (h : supp f = supp g) : f=g := by
  funext x
  have a : f x≠0 ↔ g x≠0 := by simp only [←mem_supp,h]
  rcases bitCases (f x) with e|e <;> rcases bitCases (g x) with b|b <;> simp_all

end Binary60.Low
