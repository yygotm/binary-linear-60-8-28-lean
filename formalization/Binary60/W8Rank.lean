import Binary60.W8Layer

namespace Binary60.Low
open CodeArithmetic BinaryBasics
open scoped BigOperators Classical

def combinations (q : Fin 3→Y→F) : X →ₗ[F] (Y→F) where
  toFun a y := dot a (fun i => q i y)
  map_add' a b := funext fun _ => dot_add_left a b _
  map_smul' r a := by funext y; simp [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

abbrev V (q : Fin 3→Y→F) := (combinations q).range

theorem row_mem (q : Fin 3→Y→F) (i : Fin 3) : q i ∈ V q := by
  refine ⟨Pi.single i 1,?_⟩
  funext y; simp [combinations,dot,Pi.single_apply,ite_mul]

theorem deg_comb {q : Fin 3→Y→F} (d : ∀ i,degreeLE 2 (q i)) (g : V q) : degreeLE 2 g.val := by
  obtain ⟨a,ha⟩ := g.property
  rw [←ha]; change degreeLE 2 (fun y => ∑ i, a i*q i y)
  apply sumDeg 2 Finset.univ (fun i y => a i*q i y)
  intro i _
  simpa using mulDeg 0 2 (constDeg (G:=Y) 0 (a i)) (d i)

theorem active_iff (q : Fin 3→Y→F) (y : Y) : y∈activeSet q ↔ ∃ g : V q,g.val y≠0 := by
  simp only [activeSet,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    have ex : ∃ i,q i y≠0 := by by_contra! all; exact h (funext all)
    obtain ⟨i,hi⟩ := ex
    exact ⟨⟨q i,row_mem q i⟩,hi⟩
  · rintro ⟨⟨_,a,rfl⟩,ha⟩ eq
    apply ha
    change dot a (fun i => q i y)=0
    rw [eq]; simp [dot]

theorem support_inside {q : Fin 3→Y→F} (g : V q) : supp g.val ⊆ activeSet q :=
  fun y hy => (active_iff q y).2 ⟨g,mem_supp.mp hy⟩

noncomputable def byMass (q : Fin 3→Y→F) (n : ℕ) := Finset.univ.filter fun g : V q => mass g.val=n

theorem mem_byMass {q : Fin 3→Y→F} {g : V q} {n} : g ∈ byMass q n ↔ mass g.val=n := by simp [byMass]

theorem mass_zero_iff {q : Fin 3→Y→F} (g : V q) : mass g.val=0 ↔ g=0 := by
  rw [←card_supp,Finset.card_eq_zero]
  constructor
  · intro h; apply Subtype.ext; funext y
    by_contra ne; have mem := (mem_supp (x:=y) (f:=g.val)).mpr ne
    simp [h] at mem
  · rintro rfl; ext y; simp [supp]

theorem spectrum_comb {q : Fin 3→Y→F} (d : ∀ i,degreeLE 2 (q i)) (lt : (activeSet q).card<16)
    (g : V q) : mass g.val=0 ∨ mass g.val=8 ∨ mass g.val=12 := by
  by_cases hz : mass g.val=0
  · exact Or.inl hz
  have bound := Finset.card_le_card (support_inside g)
  rw [card_supp] at bound
  obtain ⟨K,c,_⟩ := quad5 (deg_comb d g) (by omega) (by omega)
  rcases c with c|c
  · exact Or.inr (Or.inl c.1)
  · exact Or.inr (Or.inr c.1)

theorem evaluation_count (q : Fin 3→Y→F) (y : Y) :
    2 * (∑ g : V q, (g.val y).val) = if y∈activeSet q then Fintype.card (V q) else 0 := by
  let ev : V q →+ F := {toFun g := g.val y, map_zero' := rfl, map_add' _ _ := rfl}
  by_cases h : y∈activeSet q
  · obtain ⟨g,hg⟩ := (active_iff q y).mp h
    have ne : ev≠0 := fun e => hg (DFunLike.congr_fun e g)
    have sg := char_sum ev
    rw [if_neg ne] at sg
    have bt (u : V q) : 2*((u.val y).val:ℤ)=1-sign (ev u) := by change 2*((ev u).val:ℤ)=_; linarith [Binary58.signed_bit (ev u)]
    have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => bt u)
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,sg] at sum
    rw [if_pos h]
    simp only [sub_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at sum
    exact_mod_cast sum
  · have zero (g : V q) : g.val y=0 := by by_contra n; exact h ((active_iff q y).mpr ⟨g,n⟩)
    simp [h,zero]

theorem rank_counts {q : Fin 3→Y→F} (d : ∀ i,degreeLE 2 (q i)) (lt : (activeSet q).card<16) :
    let n := Fintype.card (V q)
    let t := (activeSet q).card
    let a := (byMass q 8).card
    let b := (byMass q 12).card
    n=1+a+b ∧ 2*(8*a+12*b)=n*t := by
  let vs := (Finset.univ : Finset (V q))
  have count (w : ℕ) : (∑ g : V q, if mass g.val=w then 1 else 0)=(byMass q w).card := by
    simp only [byMass,Finset.card_filter]
  have cz : (byMass q 0).card=1 := by
    have eq : byMass q 0={0} := by ext g; simp only [mem_byMass,Finset.mem_singleton,mass_zero_iff]
    rw [eq,Finset.card_singleton]
  have one (g : V q) : (1:ℕ)=(if mass g.val=0 then 1 else 0)+(if mass g.val=8 then 1 else 0)+(if mass g.val=12 then 1 else 0) := by
    rcases spectrum_comb d lt g with h|h|h <;> simp [h]
  have ss := Finset.sum_congr (s₁:=vs) rfl (fun g _ => one g)
  simp only [vs,Finset.sum_add_distrib,count,cz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at ss
  have val (g : V q) : mass g.val=8*(if mass g.val=8 then 1 else 0)+12*(if mass g.val=12 then 1 else 0) := by
    rcases spectrum_comb d lt g with h|h|h <;> simp [h]
  have sv := Finset.sum_congr (s₁:=vs) rfl (fun g _ => val g)
  simp only [vs,Finset.sum_add_distrib,←Finset.mul_sum,count] at sv
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _ => evaluation_count q y)
  rw [←Finset.mul_sum,Finset.sum_comm] at e
  change 2*(∑ g : V q,mass g.val)=_ at e
  rw [sv,Finset.sum_ite_mem] at e
  refine ⟨ss,?_⟩
  simpa [Nat.mul_comm] using e

theorem rank_table {q : Fin 3→Y→F} (d : ∀ i,degreeLE 2 (q i)) (lt : (activeSet q).card<16) :
    let n := Fintype.card (V q)
    let t := (activeSet q).card
    let a := (byMass q 8).card
    (n=1 ∧ t=0) ∨ (n=2 ∧ t=8 ∧ a=1) ∨ (n=2 ∧ t=12 ∧ a=0) ∨
    (n=4 ∧ t=12 ∧ a=3) ∨ (n=4 ∧ t=14 ∧ a=2) ∨ (n=8 ∧ t=14 ∧ a=7) ∨ (n=8 ∧ t=15) := by
  obtain ⟨sz,mom⟩ := rank_counts d lt
  have rank := (combinations q).finrank_range_le
  change Module.finrank F (V q) ≤ Module.finrank F X at rank
  rw [Module.finrank_fin_fun] at rank
  have card := Module.card_eq_pow_finrank (K:=F) (V:=V q)
  change Fintype.card (V q)=2^Module.finrank F (V q) at card
  rcases (show Module.finrank F (V q)=0 ∨ Module.finrank F (V q)=1 ∨ Module.finrank F (V q)=2 ∨ Module.finrank F (V q)=3 by omega) with hr|hr|hr|hr <;>
    rw [hr] at card <;> norm_num1 at card <;> rw [card] at sz mom ⊢ <;> omega

end Binary60.Low
