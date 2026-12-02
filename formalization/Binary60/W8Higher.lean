import Binary60.W8RankOne
namespace Binary60.Low
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

-- Both rank-two and rank-three rows with t=14 contain two independent
-- minimum quadratics. Their union already witnesses the obstruction.
theorem no_fourteen {q : Fin 3→Y→F} {b : Y→F} (dq : ∀ i,degreeLE 2 (q i)) (db : degreeLE 3 b)
    (low : mass (model q b)<64) (tc : (activeSet q).card=14) (n8 : 1<(byMass q 8).card) : False := by
  let T := activeSet q
  let B := supp b
  have eq := layer_total q b
  change mass (model q b)=32+2*T.card+2*(T\B).card+6*(B\T).card at eq
  change T.card=14 at tc
  have ge := gap_even (A:=B) (B:=T) (parity3 db) (by omega)
  have gc := gap_count B T
  have bt : B=T := gap_zero (by omega)
  have totalT : total T=0 := bt ▸ center3 db
  obtain ⟨p⟩ := two_supports dq (by change T.card<16; omega) n8
  let A := supp p.u.val
  let C := supp p.v.val
  have fa := quad_flat (deg_comb dq p.u) p.usize
  have fc := quad_flat (deg_comb dq p.v) p.vsize
  have za : total A=0 := center3 (raiseDeg (deg_comb dq p.u))
  have zc : total C=0 := center3 (raiseDeg (deg_comb dq p.v))
  have sub : A∪C ⊆ T := Finset.union_subset (support_inside p.u) (support_inside p.v)
  have sum := total_union A C
  rw [za,zc,add_zero] at sum
  rcases p.geometry with short|full
  · obtain ⟨un,hi⟩ := short
    have fi := flat_inter fa fc
    have zero : total (A∩C)=0 := (four_flat_iff hi).mp fi
    rw [zero,add_zero] at sum
    have two := total_two_ne (S:=T\(A∪C)) (by rw [Finset.card_sdiff_of_subset sub,tc,un])
    have join := total_diff sub
    rw [sum,totalT,add_zero] at join; exact two join
  · obtain ⟨un,hi⟩ := full
    have same := Finset.eq_of_subset_of_card_le sub ((tc.trans un.symm).le)
    have two := total_two_ne hi
    rw [same,totalT,zero_add] at sum
    exact two sum

theorem rank_two_small {q : Fin 3→Y→F} {b : Y→F} (dq : ∀ i,degreeLE 2 (q i)) (db : degreeLE 3 b)
    (low : mass (model q b)<64) (sz : Fintype.card (V q)=4) (tc : (activeSet q).card=12)
    (n8 : 1<(byMass q 8).card) : Result (model q b) := by
  let T := activeSet q
  let B := supp b
  obtain ⟨p⟩ := two_supports dq (by omega) n8
  let A := supp p.u.val
  let C := supp p.v.val
  have fa := quad_flat (deg_comb dq p.u) p.usize
  have fc := quad_flat (deg_comb dq p.v) p.vsize
  have za : total A=0 := center3 (raiseDeg (deg_comb dq p.u))
  have zc : total C=0 := center3 (raiseDeg (deg_comb dq p.v))
  have sub : A∪C ⊆ T := Finset.union_subset (support_inside p.u) (support_inside p.v)
  have le := Finset.card_le_card sub
  change T.card=12 at tc
  have geom := p.geometry
  change ((A∪C).card=12 ∧ (A∩C).card=4) ∨ ((A∪C).card=14 ∧ (A∩C).card=2) at geom
  have un : (A∪C).card=12 := by omega
  have hi : (A∩C).card=4 := by omega
  have uni := Finset.eq_of_subset_of_card_le sub (tc.trans un.symm).le
  have fi := flat_inter fa fc
  have zi : total (A∩C)=0 := (four_flat_iff hi).mp fi
  have zt := total_union A C
  rw [uni,za,zc,zi,add_zero,add_zero] at zt
  have gapc := gap_count B T
  have ge := gap_even (A:=B) (B:=T) (parity3 db) (by omega)
  have zg := total_gap B T
  rw [show total B=0 from center3 db,zt,add_zero] at zg
  have neq : (gap B T).card≠2 := fun h => total_two_ne h zg
  have eq := layer_total q b
  change mass (model q b)=32+2*T.card+2*(T\B).card+6*(B\T).card at eq
  have bt : B=T := gap_zero (by omega)
  have empty : (T\B).card=0 ∧ (B\T).card=0 := by simp [bt]
  obtain ⟨K,r,inv⟩ := directions (s:=2) fi hi
  have pu := (stable_supp _ _).mp (inv A fa Finset.inter_subset_left)
  have pv := (stable_supp _ _).mp (inv C fc Finset.inter_subset_right)
  have sb : Stable K B := by rw [bt,←uni]; exact stable_union (inv A fa Finset.inter_subset_left) (inv C fc Finset.inter_subset_right)
  have nu : p.u≠0 := by intro e; have := (mass_zero_iff _).mpr e; have := p.usize; omega
  have nv : p.v≠0 := by intro e; have := (mass_zero_iff _).mpr e; have := p.vsize; omega
  exact Or.inr (Or.inr ⟨by omega,model_period K (by omega)
    (two_pres sz p.u p.v nu nv p.different pu pv) ((stable_supp _ _).mp sb)⟩)

theorem model_result {q : Fin 3→Y→F} {b : Y→F} (dq : ∀ i,degreeLE 2 (q i)) (db : degreeLE 3 b)
    (low : mass (model q b)<64) : Result (model q b) := by
  have eq := layer_total q b
  have rows := rank_table dq (by omega)
  rcases rows with h|h|h|h|h|h|h
  · exact rank_zero db low h.2
  · exact rank_one dq db low h.1 (Or.inl h.2.1)
  · exact rank_one dq db low h.1 (Or.inr h.2.1)
  · exact rank_two_small dq db low h.1 h.2.1 (by omega)
  · exact (no_fourteen dq db low h.2.1 (by omega)).elim
  · exact (no_fourteen dq db low h.2.1 (by omega)).elim
  · have t := h.2
    have ge := gap_count (supp b) (activeSet q)
    have same : supp b=activeSet q := gap_zero (by omega)
    have parity := parity3 db
    rw [same,t] at parity
    omega

end Binary60.Low
