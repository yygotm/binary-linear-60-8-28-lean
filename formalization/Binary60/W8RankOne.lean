import Binary60.W8Span
namespace Binary60.Low
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

def Result {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] (f : G→F) :=
  HasPeriods f 5 ∨ (mass f=48 ∧ HasPeriods f 3) ∨ (mass f=56 ∧ HasPeriods f 1)

theorem rank_zero {q : Fin 3→Y→F} {b : Y→F} (db : degreeLE 3 b)
    (low : mass (model q b)<64) (empty : (activeSet q).card=0) : Result (model q b) := by
  have et := Finset.card_eq_zero.mp empty
  have z (i : Fin 3) (y : Y) : q i y=0 := by
    by_contra ne
    have mem := (active_iff q y).mpr ⟨⟨q i,row_mem q i⟩,ne⟩
    simp [et] at mem
  have eq := layer_total q b
  simp [et] at eq
  have even := parity3 db
  by_cases emp : (supp b).card=0
  · have h : ∀ y,b y=0 := by
      intro y; by_contra ne
      have := (mem_supp (f:=b) (x:=y)).mpr ne
      simp [Finset.card_eq_zero.mp emp] at this
    exact Or.inl (model_period ⊤ (by simp [Y,Word]) (by simp [z]) (by simp [h]))
  · have four := small3 db (Finset.card_pos.mp (by omega))
    have sz : (supp b).card=4 := by omega
    have flat := (four_flat_iff sz).mpr (center3 db)
    obtain ⟨K,r,stable⟩ := directions (s:=2) flat sz
    exact Or.inr (Or.inr ⟨by omega,model_period K (by omega) (by simp [z])
      ((stable_supp K b).mp (stable _ flat (by rfl)))⟩)

private theorem gap_out (B T : Finset Y) : gap B T \ T=B \ T := by
  ext x
  simp only [gap, Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem rank_one {q : Fin 3→Y→F} {b : Y→F} (dq : ∀ i,degreeLE 2 (q i)) (db : degreeLE 3 b)
    (low : mass (model q b)<64) (sz : Fintype.card (V q)=2)
    (tc : (activeSet q).card=8 ∨ (activeSet q).card=12) : Result (model q b) := by
  obtain ⟨u,nu,ut⟩ := rank_one_support sz
  let T := supp u.val
  let B := supp b
  let H := supp (b+u.val)
  have hdiff : H=gap B T := supp_sum b u.val
  have count := gap_count B T
  rw [←hdiff] at count
  have out : H \ T = B \ T := by rw [hdiff,gap_out]
  have eq := layer_total q b
  rw [←ut] at eq tc
  change mass (model q b)=32+2*T.card+2*(T\B).card+6*(B\T).card at eq
  have d := deg_comb dq u
  have dh : degreeLE 3 (b+u.val) := addDeg 3 db (raiseDeg d)
  have even := parity3 dh
  change 2 ∣ H.card at even
  have nz (ne : H.card≠0) : 4≤H.card := small3 dh (Finset.card_pos.mp (show 0<H.card from Nat.pos_of_ne_zero ne))
  have recover {K : Submodule F Y} (p : Pres K u.val) (h : Pres K (b+u.val)) : Pres K b := by
    intro a ha y
    have e := h a ha y
    change b (y+a)+u.val (y+a)=b y+u.val y at e
    rw [p _ ha _] at e; exact add_right_cancel e
  have zero_gap (hz : H.card=0) : b=u.val := supp_eq (gap_zero (hdiff ▸ hz))
  rcases tc with t8|t12
  · change T.card=8 at t8
    have af := quad_flat d ((card_supp _).symm.trans t8)
    by_cases hz : H.card=0
    · have eb := zero_gap hz
      have gapz := Finset.card_eq_zero.mp hz
      obtain ⟨K,r,inv⟩ := directions (s:=3) af t8
      have pu := (stable_supp K u.val).mp (inv T af (by rfl))
      exact Or.inr (Or.inl ⟨by omega,model_period K r.ge (one_pres sz u nu pu) (eb ▸ pu)⟩)
    have minimum := nz hz
    by_cases h4 : H.card=4
    · have hf := (four_flat_iff h4).mpr (center3 dh)
      have sub := contained_four af hf h4 (by rw [out]; omega)
      have se : (B\T).card=0 := by rw [←out,Finset.sdiff_eq_empty_iff_subset.mpr sub]; rfl
      obtain ⟨K,r,inv⟩ := directions (s:=2) hf h4
      have pu := (stable_supp K u.val).mp (inv _ af sub)
      have ph := (stable_supp K (b+u.val)).mp (inv _ hf (by rfl))
      exact Or.inr (Or.inr ⟨by omega,model_period K (by omega) (one_pres sz u nu pu) (recover pu ph)⟩)
    · have h6 : H.card=6 := by omega
      have sub : H⊆T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by rw [out]; omega))
      have two := total_two_ne (S:=T\H) (by rw [Finset.card_sdiff_of_subset sub,t8,h6])
      have sum := total_diff sub
      have ht : total T=0 := center3 (raiseDeg d)
      have hh : total H=0 := center3 dh
      rw [hh,ht,add_zero] at sum
      exact (two sum).elim
  · change T.card=12 at t12
    have hz : H.card=0 := by by_contra ne; have := nz ne; omega
    have eb := zero_gap hz
    have md : mass u.val=12 := (card_supp _).symm.trans t12
    obtain ⟨K,opts,inv⟩ := quad5 d (by omega) (by omega)
    have r : Module.finrank F K=1 := by omega
    exact Or.inr (Or.inr ⟨by omega,model_period K r.ge (one_pres sz u nu inv) (eb ▸ inv)⟩)

end Binary60.Low
