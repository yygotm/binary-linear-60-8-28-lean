import Binary58.Incidence
import Binary58.LocalMoments
import Binary58.IntegerProfiles

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private def pairMatch (u v i j : ℤ) : Prop := (u=i ∧ v=j) ∨ (u=j ∧ v=i)
private def mark (u v i j : ℤ) : ℤ := if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then 1 else 0

-- The only positive unordered types with both entries ≤5 and product ≤6.
private theorem small_table : ∀ a b : Fin 6, a.val*b.val ≤ 6 →
    let u : ℤ := a.val
    let v : ℤ := b.val
    u*v = 1*mark u v 1 1 + 2*mark u v 1 2 + 3*mark u v 1 3 + 4*mark u v 1 4 + 5*mark u v 1 5 + 4*mark u v 2 2 + 6*mark u v 2 3 ∧
    u*v*(u+v) = 2*mark u v 1 1 + 6*mark u v 1 2 + 12*mark u v 1 3 + 20*mark u v 1 4 + 30*mark u v 1 5 + 16*mark u v 2 2 + 30*mark u v 2 3 := by decide

private theorem occurs {C : BinaryCode 58} (four : ∀ x : C, 4 ∣ hammingNorm x.val)
    (c y : C) (hne : y≠c) (i : ℕ) (eq : excess y.val=(i:ℤ)) :
    (if excess c.val=i then (1:ℤ) else 0) < A C i := by
  classical
  let s := Finset.univ.filter (fun x : C => hammingNorm x.val=28+4*i)
  have eqw (x : C) (h : excess x.val=(i:ℤ)) : x∈s := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have := weight_eq (four x)
    omega
  change _ < (s.card:ℤ)
  by_cases hc : excess c.val=i
  · rw [if_pos hc]
    by_contra! hn
    exact hne (Finset.card_le_one.mp (by exact_mod_cast hn) y (eqw y eq) c (eqw c hc))
  · rw [if_neg hc]
    exact_mod_cast (Finset.card_pos.mpr ⟨y,eqw y eq⟩)

private theorem aggregate_pairs {α : Type*} (P : Finset α) (u v : α → ℤ)
    (D H t D₀ : ℤ) (bd : D₀ ≤ D) (bn : 0 ≤ D₀)
    (ub : ∀ x ∈ P, 0 ≤ u x ∧ u x ≤ 5) (vb : ∀ x ∈ P, 0 ≤ v x ∧ v x ≤ 5)
    (budget : 6-t-2*D+4*D₀ ≤ 6)
    (mom2 : (∑ x ∈ P, u x*v x) = 6-t-2*D+4*D₀)
    (mom3 : (∑ x ∈ P, u x*v x*(u x+v x)) = 7*t^2-57*t+33+H-D+4*D₀)
    (a : ℕ → ℤ) (absent : ∀ (i : ℕ), a i ≤ (if t=i then 1 else 0) →
      ∀ x ∈ P, u x≠i ∧ v x≠i) :
    PairData D H t (a 1) (a 2) (a 3) (a 4) (a 5) := by
  classical
  have Dcast : (D₀.toNat : ℤ)=D₀ := Int.toNat_of_nonneg bn
  let b := fun i j : ℤ => (P.filter fun x => pairMatch (u x) (v x) i j).card
  have totals (i j : ℤ) :
      (∑ x ∈ P, mark (u x) (v x) i j) = (b i j : ℤ) := by
    dsimp only [b]
    rw [Finset.card_filter (fun x => pairMatch (u x) (v x) i j) P]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hit : pairMatch (u x) (v x) i j
    · simp only [if_pos hit,Nat.cast_one]; exact if_pos hit
    · simp only [if_neg hit,Nat.cast_zero]; exact if_neg hit
  have cap (x : α) (hx : x∈P) : u x*v x ≤ 6 := by
    calc
      u x*v x ≤ ∑ y ∈ P, u y*v y := Finset.single_le_sum (fun y hy => mul_nonneg (ub y hy).1 (vb y hy).1) hx
      _ = _ := mom2
      _ ≤ _ := budget
  have table (x : α) (hx : x∈P) :
    u x*v x = 1*mark (u x) (v x) 1 1 + 2*mark (u x) (v x) 1 2 + 3*mark (u x) (v x) 1 3 + 4*mark (u x) (v x) 1 4 + 5*mark (u x) (v x) 1 5 + 4*mark (u x) (v x) 2 2 + 6*mark (u x) (v x) 2 3 ∧
    u x*v x*(u x+v x) = 2*mark (u x) (v x) 1 1 + 6*mark (u x) (v x) 1 2 + 12*mark (u x) (v x) 1 3 + 20*mark (u x) (v x) 1 4 + 30*mark (u x) (v x) 1 5 + 16*mark (u x) (v x) 2 2 + 30*mark (u x) (v x) 2 3 := by
    have hu := ub x hx
    have hv := vb x hx
    let a : Fin 6 := ⟨(u x).toNat,by omega⟩
    let d : Fin 6 := ⟨(v x).toNat,by omega⟩
    have h₁ : (a.val:ℤ)=u x := Int.toNat_of_nonneg hu.1
    have h₂ : (d.val:ℤ)=v x := Int.toNat_of_nonneg hv.1
    have hab : (a.val:ℤ)*d.val≤6 := by rw [h₁,h₂]; exact cap x hx
    have h := small_table a d (by exact_mod_cast hab)
    dsimp only at h
    rw [h₁,h₂] at h
    exact h
  have sum2 := Finset.sum_congr (s₁:=P) (s₂:=P) rfl (fun x hx => (table x hx).1)
  have sum3 := Finset.sum_congr (s₁:=P) (s₂:=P) rfl (fun x hx => (table x hx).2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,totals] at sum2 sum3

  have empty (i : ℕ) (hi : a i ≤ (if t=i then 1 else 0)) (a d : ℤ) (he : a=i ∨ d=i) :
      b a d=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hm,hit⟩ := Finset.mem_filter.mp hx
    have no := absent i hi x hm
    unfold pairMatch at hit
    omega
  refine ⟨D₀.toNat,b 1 1,b 1 2,b 1 3,b 1 4,b 1 5,b 2 2,b 2 3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Dcast] using bd
  · rw [Dcast, ← mom2, sum2]; ring
  · rw [Dcast, ← mom3, sum3]
  · intro h
    simp [empty 1 h 1 1 (by decide),empty 1 h 1 2 (by decide),empty 1 h 1 3 (by decide),empty 1 h 1 4 (by decide),empty 1 h 1 5 (by decide)]
  · intro h
    simp [empty 2 h 1 2 (by decide),empty 2 h 2 2 (by decide),empty 2 h 2 3 (by decide)]
  · intro h
    simp [empty 3 h 1 3 (by decide),empty 3 h 2 3 (by decide)]
  · intro h
    simp [empty 4 h 1 4 (by decide)]
  · intro h
    simp [empty 5 h 1 5 (by decide)]


-- Work over an arbitrary finite set so this implication applies to actual pairs
-- without reducing the set of words in a concrete ambient space.
private theorem aggregate_reps {α : Type*} [Zero α] [Add α]
    (P : Finset α) (c : α) (u : α → ℤ) (a : ℕ → ℤ) (D H D₀ : ℤ)
    (bd : D₀≤D) (bn : 0≤D₀) (budget : 6-u c-2*D+4*D₀ ≤ 6)
    (lim : ∀ x : α, x≠0 → 0≤u x ∧ u x≤5)
    (diffs : ∀ x ∈ P, x≠0 ∧ x≠c ∧ x+c≠0 ∧ x+c≠c)
    (occur : ∀ (y : α), y≠c → ∀ i : ℕ, u y=i → (if u c=i then (1:ℤ) else 0) < a i)
    (m₂ : (∑ x ∈ P, u x*u (x+c))=6-u c-2*D+4*D₀)
    (m₃ : (∑ x ∈ P, u x*u (x+c)*(u x+u (x+c)))=7*(u c)^2-57*u c+33+H-D+4*D₀) :
    PairData D H (u c) (a 1) (a 2) (a 3) (a 4) (a 5) := by
  apply aggregate_pairs P u (fun x => u (x+c)) D H (u c) D₀ bd bn
    (fun x hx => lim x (diffs x hx).1) (fun x hx => lim (x+c) (diffs x hx).2.2.1)
    budget m₂ m₃ a
  intro i hi x hx
  exact ⟨fun eq => (not_lt_of_ge hi) (occur x (diffs x hx).2.1 i eq),
    fun eq => (not_lt_of_ge hi) (occur (x+c) (diffs x hx).2.2.2 i eq)⟩

private noncomputable def pairReps {n : ℕ} (C : BinaryCode n) (j : Fin n) : Finset C := (half C j).erase 0

private theorem pair_diffs {n : ℕ} {C : BinaryCode n} (c : C) (j : Fin n)
    (hj : c.val j ≠ 0) (x : C) (hx : x ∈ pairReps C j) :
    x≠0 ∧ x≠c ∧ x+c≠0 ∧ x+c≠c := by
  classical
  have hx' : x≠0 ∧ x∈half C j := Finset.mem_erase.mp hx
  have hz : x.val j=0 := (Finset.mem_filter.mp hx'.2).2
  refine ⟨hx'.1,?_,?_,?_⟩
  · intro he; exact hj (he ▸ hz)
  · intro he
    have eq := congrArg (fun y : C => y.val j) he
    change x.val j+c.val j=0 at eq
    exact hj (by simpa only [hz,zero_add] using eq)
  · intro he
    apply hx'.1
    exact add_right_cancel (show x+c=0+c by simpa only [zero_add] using he)

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 500000 in
theorem pair_data_of_word {C : BinaryCode 58} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 28)
    (hf : full C) (four : ∀ x : C, 4 ∣ hammingNorm x.val)
    (hs : ∀ x : C, hammingNorm x.val ∈ ({0,28,32,36,40,44,48} : Finset ℕ))
    (c : C) (tau : 2 ≤ excess c.val ∧ excess c.val ≤ 5) :
    PairData (dup C Finset.univ) (halfLines C) (excess c.val) (A C 1) (A C 2) (A C 3) (A C 4) (A C 5) := by
  classical
  have hc : c≠0 := by rintro rfl; simp [excess_zero] at tau
  obtain ⟨j,hj⟩ : ∃ j, c.val j≠0 := by
    by_contra! h
    exact hc (Subtype.ext (funext h))
  have gt : 32<hammingNorm c.val := by have := weight_eq (four c); omega
  let P := pairReps C j
  let u := fun x : C => excess x.val
  let v := fun x : C => excess (x+c).val
  let D₀ := dup C (outside c.val)
  let D := dup C Finset.univ
  obtain ⟨mom2,mom3⟩ := local_moments hk hf four hs c j hj (no_outside_triple hk hd hf c gt)
  change (∑ x ∈ P, u x*v x) = 6-u c-2*D+4*D₀ at mom2
  change (∑ x ∈ P, u x*v x*(u x+v x)) = 7*(u c)^2-57*u c+33+halfLines C-D+4*D₀ at mom3
  have Dle : D ≤ 1 := dup_le_one hk hd
  have hD : D₀≤D := dup_mono C (Finset.subset_univ _)
  have hD₀ : 0≤D₀ := dup_nonneg C _
  have diffs (x : C) (hx : x∈P) : x≠0 ∧ x≠c ∧ x+c≠0 ∧ x+c≠c := by
    change x ∈ pairReps C j at hx
    exact pair_diffs (C:=C) c j hj x hx
  have lim (x : C) (h : x≠0) : 0 ≤ excess x.val ∧ excess x.val ≤ 5 := by
    have lo := hd _ x.property (fun e => h (Subtype.ext e))
    have hit := hs x
    simp only [Finset.mem_insert,Finset.mem_singleton] at hit
    have := weight_eq (four x)
    omega
  have budget : 6-u c-2*D+4*D₀ ≤ 6 := by
    change 2 ≤ u c ∧ u c ≤ 5 at tau
    omega
  exact aggregate_reps P c u (A C) D (halfLines C) D₀ hD hD₀ budget
    lim diffs (occurs four c) mom2 mom3
end Binary58
