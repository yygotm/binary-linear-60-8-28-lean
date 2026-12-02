import Binary60.W8Sets
namespace Binary60.Low
open CodeArithmetic BinaryBasics
open scoped BigOperators Classical

theorem eq_or_eq_of_two {q : Fin 3→Y→F} (sz : Fintype.card (V q)=2)
    (u : V q) (hu : u≠0) (v : V q) : v=0 ∨ v=u := by
  have c : ({u,0} : Finset (V q)).card=2 := by simp [hu]
  have eq := Finset.eq_of_subset_of_card_le (Finset.subset_univ ({u,0} : Finset (V q))) (by rw [Finset.card_univ,sz,c])
  have mem := eq.symm ▸ (Finset.mem_univ v)
  simpa only [Finset.mem_insert,Finset.mem_singleton,or_comm] using mem

theorem pair_span {q : Fin 3→Y→F} (sz : Fintype.card (V q)=4)
    (u v : V q) (hu : u≠0) (hv : v≠0) (ne : u≠v) (w : V q) :
    w=0 ∨ w=u ∨ w=v ∨ w=u+v := by
  have uv : u+v≠0 := by
    intro h; apply ne; apply Subtype.ext; funext y
    have e := congrFun (congrArg Subtype.val h) y
    change u.val y+v.val y=0 at e
    have hneg := eq_neg_of_add_eq_zero_left e
    simpa [CharTwo.neg_eq] using hneg
  have a : u≠u+v := by intro e; apply hv; exact (add_left_cancel (a:=u) (by simpa only [add_zero] using e)).symm
  have b : v≠u+v := by intro e; apply hu; exact (add_right_cancel (b:=v) (by simpa only [zero_add] using e)).symm
  let S : Finset (V q) := {0,u,v,u+v}
  have c : S.card=4 := by simp [S,Ne.symm hu,Ne.symm hv,Ne.symm uv,ne,a,b]
  have eq := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by rw [Finset.card_univ,sz,c])
  have mem : w∈S := eq ▸ Finset.mem_univ w
  simpa only [S,Finset.mem_insert,Finset.mem_singleton] using mem

theorem rank_one_support {q : Fin 3→Y→F} (sz : Fintype.card (V q)=2) :
    ∃ u : V q, u≠0 ∧ supp u.val=activeSet q := by
  obtain ⟨u,hu⟩ := Fintype.exists_ne_of_one_lt_card (show 1<Fintype.card (V q) by omega) (0 : V q)
  refine ⟨u,hu,Finset.Subset.antisymm (support_inside u) ?_⟩
  intro y hy
  obtain ⟨v,hv⟩ := (active_iff q y).mp hy
  rcases eq_or_eq_of_two sz u hu v with rfl|rfl
  · exact (hv rfl).elim
  · exact mem_supp.mpr hv

theorem one_pres {q : Fin 3→Y→F} {K : Submodule F Y} (sz : Fintype.card (V q)=2)
    (u : V q) (hu : u≠0) (p : Pres K u.val) : ∀ a∈K,∀ i y,q i (y+a)=q i y := by
  intro a ha i y
  let v : V q := ⟨q i,row_mem q i⟩
  change v.val (y+a)=v.val y
  rcases eq_or_eq_of_two sz u hu v with e|e
  · rw [e]; rfl
  · rw [e]; exact p _ ha _

theorem two_pres {q : Fin 3→Y→F} {K : Submodule F Y} (sz : Fintype.card (V q)=4)
    (u v : V q) (hu : u≠0) (hv : v≠0) (ne : u≠v) (p : Pres K u.val) (r : Pres K v.val) :
    ∀ a∈K,∀ i y,q i (y+a)=q i y := by
  intro a ha i y
  let w : V q := ⟨q i,row_mem q i⟩
  change w.val (y+a)=w.val y
  rcases pair_span sz u v hu hv ne w with e|e|e|e
  · rw [e]; rfl
  · rw [e]; exact p _ ha _
  · rw [e]; exact r _ ha _
  · rw [e]; exact congrArg₂ (·+·) (p _ ha _) (r _ ha _)

structure TwoSupports (q : Fin 3→Y→F) where
  u : V q
  v : V q
  different : u≠v
  usize : mass u.val=8
  vsize : mass v.val=8
  geometry : let A:=supp u.val; let B:=supp v.val
             ((A∪B).card=12 ∧ (A∩B).card=4) ∨ ((A∪B).card=14 ∧ (A∩B).card=2)

theorem two_supports {q : Fin 3→Y→F} (d : ∀ i,degreeLE 2 (q i))
    (lt : (activeSet q).card<16) (lo : 1<(byMass q 8).card) : Nonempty (TwoSupports q) := by
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp lo
  have a := mem_byMass.mp hu
  have b := mem_byMass.mp hv
  refine ⟨⟨u,v,ne,a,b,?_⟩⟩
  let A := supp u.val
  let B := supp v.val
  have sc := spectrum_comb d lt (u+v)
  have nz : mass (u+v).val≠0 := by
    intro h; apply ne
    have eq := (mass_zero_iff _).mp h
    have k := eq_neg_of_add_eq_zero_left eq
    apply Subtype.ext; funext y
    simpa only [Submodule.coe_neg,Pi.neg_apply,CharTwo.neg_eq] using congrFun (congrArg Subtype.val k) y
  have sum : (gap A B).card=mass (u+v).val := by rw [← supp_sum]; exact card_supp _
  have ca : A.card=8 := (card_supp _).trans a
  have cb : B.card=8 := (card_supp _).trans b
  have e1 := diff_count A B; have e2 := diff_count B A
  rw [Finset.inter_comm B A] at e2
  have eq := gap_count A B
  have un := Finset.card_union_add_card_inter A B
  change ((A∪B).card=12 ∧ (A∩B).card=4) ∨ ((A∪B).card=14 ∧ (A∩B).card=2)
  omega

end Binary60.Low
