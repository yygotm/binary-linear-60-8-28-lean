import Binary60.W8Rank
namespace Binary60.Low
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

-- The size and first binary moment of discrepancies of two supports.
def gap (A B : Finset Y) := (A \ B) ∪ (B \ A)

theorem diff_count (A B : Finset Y) : (A \ B).card+(A∩B).card=A.card := by
  have eq : A \ B = A \ (A∩B) := by ext x; simp <;> tauto
  rw [eq,Finset.card_sdiff_of_subset Finset.inter_subset_left]
  have := Finset.card_le_card (Finset.inter_subset_left (s₁:=A) (s₂:=B)); omega

theorem gap_count (A B : Finset Y) : (gap A B).card=(A\B).card+(B\A).card := by
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr; intro x hx hy
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

theorem total_diff {S T : Finset Y} (inc : S ⊆ T) : total (T \ S)+total S=total T :=
  Finset.sum_sdiff inc

theorem total_gap (A B : Finset Y) : total (gap A B)=total A+total B := by
  have disj : Disjoint (A\B) (B\A) := Finset.disjoint_left.mpr fun x hx hy =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have s1 : A \ (A∩B)=A\B := by ext; simp <;> tauto
  have s2 : B \ (A∩B)=B\A := by ext; simp <;> tauto
  have h1 := total_diff (Finset.inter_subset_left (s₁:=A) (s₂:=B))
  have h2 := total_diff (Finset.inter_subset_right (s₁:=A) (s₂:=B))
  rw [s1] at h1; rw [s2] at h2
  rw [←h1,←h2,show ∀ a b c : Y, (a+c)+(b+c)=a+b+(c+c) by intros; abel,doubleY,add_zero]
  exact Finset.sum_union disj

theorem gap_zero {S T : Finset Y} (h : (gap S T).card=0) : S=T := by
  have e := gap_count S T
  have h1 := Finset.card_eq_zero.mp (show (S\T).card=0 by omega)
  have h2 := Finset.card_eq_zero.mp (show (T\S).card=0 by omega)
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1) (Finset.sdiff_eq_empty_iff_subset.mp h2)

theorem gap_even {A B : Finset Y} (a : 2∣A.card) (b : 2∣B.card) : 2∣(gap A B).card := by
  have x := diff_count A B; have y := diff_count B A; rw [Finset.inter_comm B A] at y
  rw [gap_count]; omega

theorem supp_sum (f g : Y→F) : supp (f+g)=gap (supp f) (supp g) := by
  ext y
  rcases bitCases (f y) with h|h <;> rcases bitCases (g y) with k|k <;>
    simp [gap,mem_supp,Pi.add_apply,h,k,CharTwo.add_self_eq_zero]

theorem flat_pow {S : Finset Y} (f : Flat S) (p : 0<S.card) : ∃ k, S.card=2^k := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp p
  have eq := direction_card S f a ha
  rw [Module.card_eq_pow_finrank (K:=F)] at eq
  exact ⟨_,eq.symm⟩

theorem contained_four {A H : Finset Y} (af : Flat A) (hf : Flat H)
    (size : H.card=4) (out : (H \ A).card≤1) : H⊆A := by
  have sum := diff_count H A
  let I := H∩A
  obtain ⟨k,hk⟩ := flat_pow (flat_inter hf af) (by omega)
  have ne : 2^k≠3 := by
    rcases k with _|k
    · decide
    · rw [pow_succ]; omega
  have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁:=H) (s₂:=A)) (by omega)
  exact eq ▸ Finset.inter_subset_right

def Stable (K : Submodule F Y) (S : Finset Y) := ∀ u∈K, ∀ y, y+u∈S ↔ y∈S
def Pres (K : Submodule F Y) (g : Y→F) := ∀ u∈K, ∀ y, g (y+u)=g y

theorem stable_supp (K : Submodule F Y) (g : Y→F) : Stable K (supp g) ↔ Pres K g := by
  constructor
  · intro h u hu y
    have iff := h u hu y
    simp only [mem_supp] at iff
    rcases bitCases (g (y+u)) with a|a <;> rcases bitCases (g y) with b|b <;> simp_all
  · intro h u hu y; simp only [mem_supp,h u hu y]

theorem stable_union {K A B} (a : Stable K A) (b : Stable K B) : Stable K (A∪B) := by
  intro u hu y; simp only [Finset.mem_union,a u hu y,b u hu y]

theorem stable_gap {K A B} (a : Stable K A) (b : Stable K B) : Stable K (gap A B) := by
  intro u hu y; simp only [gap,Finset.mem_union,Finset.mem_sdiff,a u hu y,b u hu y]

theorem directions {S : Finset Y} (h : Flat S) {s : ℕ} (hs : S.card=2^s) :
    ∃ K : Submodule F Y, Module.finrank F K=s ∧ ∀ T : Finset Y, Flat T → S⊆T → Stable K T := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<S.card by rw [hs]; positivity)
  let K := direction S h a ha
  have card := direction_card S h a ha
  rw [Module.card_eq_pow_finrank (K:=F),hs] at card
  change 2^Module.finrank F K=2^s at card
  exact ⟨K,(Nat.pow_right_injective (by decide : 1<2)) card,fun T ht sub u hu y =>
    direction_preserves h ht a ha sub hu y⟩

end Binary60.Low
