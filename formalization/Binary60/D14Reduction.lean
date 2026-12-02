import Binary60.Reduction

namespace Binary60.Distance14
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem compressed {n k d N : ℕ} {C : BinaryCode n} (hk : rank C = k)
    (hd : HasMinDistanceAtLeast C d) (hle : effective C ≤ N) :
    ∃ E : BinaryCode N, rank E = k ∧ HasMinDistanceAtLeast E d :=
  pad_to (compressMap C).range
    ((LinearMap.finrank_range_of_inj (compress_injective C)).trans hk) (compress_distance hd) hle

theorem residual_exists {n k d w : ℕ} {C : BinaryCode n} (hk : rank C = k+1)
    (hd : HasMinDistanceAtLeast C d) (x : C) (hx : wt x.val = w) (hp : 0 < w)
    (hl : w < 2*d) :
    ∃ R : BinaryCode (n-w), rank R = k ∧ HasMinDistanceAtLeast R (d-w/2) := by
  have hne : x ≠ 0 := by rintro rfl; simp [wt] at hx; omega
  have h := residual_dimension hd x hne (by change wt x.val < _; omega)
  have dist := residual_distance hd x
  change HasMinDistanceAtLeast _ (d-wt x.val/2) at dist
  rw [hx] at dist
  apply compressed (C:=(puncture x.val C).range) (by unfold rank at *; omega) dist
  have he := effective_residual x
  have le := effective_le C
  change _ + wt x.val ≤ _ at he
  omega

private theorem two_sites31 {C : BinaryCode 31} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 14)
    {i j : Fin 31} (hne : i≠j) (hn : column C i ≠ 0)
    (hz : ∀ x : C, x.val i=0 → x.val j=0) : False := by
  let f := lincol C i
  have hf : f≠0 := by intro he; apply hn; ext x; exact DFunLike.congr_fun he x
  let K := f.ker.map C.subtype
  have hr : rank K = Module.finrank F f.ker :=
    (Submodule.equivMapOfInjective C.subtype C.subtype_injective f.ker).finrank_eq.symm
  have r := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  change Module.finrank F C=7 at hk
  have kd : HasMinDistanceAtLeast K 14 := by
    rintro _ ⟨x,hx,rfl⟩; exact hd _ x.property
  have off := effective_away (C:=K) {i,j} (by
    rintro ⟨_,x,hx,rfl⟩ p hp
    have hi : x.val i=0 := hx
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hi
    · obtain rfl := Finset.mem_singleton.mp h
      exact hz x hi)
  simp [hne] at off
  exact no29 (compressed (C:=K) (by omega : rank K=6) kd (by omega))

theorem projective31 {C : BinaryCode 31} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 14) :
    full C ∧ Function.Injective (column C) := by
  have someSite : ∃ i, column C i ≠ 0 := by
    by_contra! h
    have z := effective_away (C:=C) Finset.univ (fun x i _ => DFunLike.congr_fun (h i) x)
    have g0 := griesmer C 14 hd
    change g (rank C) 14 ≤ _ at g0
    rw [hk] at g0
    norm_num [g] at z g0
    omega
  obtain ⟨i,hi⟩ := someSite
  have hf : full C := by
    intro j hj
    exact two_sites31 hk hd (by rintro rfl; exact hi hj) hi (fun x _ => DFunLike.congr_fun hj x)
  refine ⟨hf,?_⟩
  intro i j he
  by_contra h
  exact two_sites31 hk hd h (hf i) (fun x hx => (DFunLike.congr_fun he x).symm.trans hx)

-- The zero error and the n possible one-coordinate errors.
private def errorWord {n : ℕ} : Option (Fin n) → Word n
  | none => 0
  | some j => fun i => if i=j then 1 else 0

private theorem error_le {n : ℕ} (i : Option (Fin n)) : wt (errorWord i) ≤ 1 := by
  cases i with
  | none => simp [errorWord,wt]
  | some j =>
    change (Finset.univ.filter (fun i : Fin n => (if i = j then (1:F) else 0) ≠ 0)).card ≤ 1
    have eq : (Finset.univ.filter (fun i : Fin n => (if i = j then (1:F) else 0) ≠ 0)) = {j} := by
      ext i; by_cases hi : i=j <;> simp [hi]
    rw [eq,Finset.card_singleton]

private theorem error_injective (n : ℕ) : Function.Injective (@errorWord n) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => simpa [errorWord] using congrFun h j
  | some i =>
    cases b with
    | none => simpa [errorWord] using congrFun h i
    | some j =>
      by_contra hn
      have hij : i ≠ j := by intro he; exact hn (congrArg some he)
      simpa [errorWord,hij] using congrFun h i

theorem ball_bound {n : ℕ} (C : BinaryCode n) (hd : HasMinDistanceAtLeast C 3) :
    2^(rank C)*(n+1) ≤ 2^n := by
  let ball (p : C × Option (Fin n)) := p.1.val + errorWord p.2
  have near (x : C) (a : Option (Fin n)) : hammingDist x.val (x.val+errorWord a) ≤ 1 := by
    rw [hammingDist_eq_hammingNorm]
    simpa using error_le a
  have inj : Function.Injective ball := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change x.val+errorWord a = y.val+errorWord b at h
    have e : x = y := by
      by_contra ne
      have dist := (distance_iff C).1 hd _ x.property _ y.property (fun he => ne (Subtype.ext he))
      have ax := near x a
      have by' := near y b
      rw [← h] at by'
      have t := hammingDist_triangle_right x.val y.val (x.val+errorWord a)
      omega
    subst y
    have := error_injective n (add_left_cancel h)
    subst b; rfl
  have hc := Fintype.card_le_of_injective ball inj
  simpa [Module.card_eq_pow_finrank (K:=F) (V:=C),rank,Word,F,ZMod.card] using hc

theorem no13 : NoCode 13 6 5 := by
  rintro ⟨C,hk,hd⟩
  let f := (extendParity (n:=13)).comp C.subtype
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (funext fun j => congrFun h j.succ)
  let E := f.range
  have er : rank E=6 := (LinearMap.finrank_range_of_inj inj).trans hk
  have ed : HasMinDistanceAtLeast E 6 := by
    rintro _ ⟨a,rfl⟩ ha
    have lo := hd _ a.property (fun h => ha ((show a=0 from Subtype.ext h) ▸ map_zero f))
    change 6 ≤ hammingNorm (extendParity a.val)
    rw [extend_weight]; omega
  have six : ∃ x : E, wt x.val = 6 := by
    by_contra! no
    have ds : HasMinDistanceAtLeast E 7 := by
      intro x hx hn
      have := ed x hx hn
      have neq := no ⟨x,hx⟩
      change hammingNorm x ≠ 6 at neq
      omega
    have gr := (griesmer E 7 ds).trans (effective_le E)
    change g (rank E) 7 ≤ 14 at gr
    rw [er] at gr
    norm_num [g] at gr
  obtain ⟨x,hx⟩ := six
  obtain ⟨R,hr,hm⟩ := residual_exists (k:=5) er ed x hx (by decide) (by decide)
  have bound := ball_bound R hm
  rw [hr] at bound
  norm_num at bound

theorem allowed {C : BinaryCode 31} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 14)
    (even : ∀ x : C, 2 ∣ wt x.val) (x : C) :
    wt x.val ∈ ({0,14,16,20,24,28,30} : Finset ℕ) := by
  by_cases hn : x=0
  · simp [hn,wt]
  have lo := hd _ x.property (fun he => hn (Subtype.ext he))
  have hi := (weight_le_effective x).trans (effective_le C)
  have he := even x
  have h18 : wt x.val ≠ 18 := fun hh => no13 (residual_exists (k:=6) hk hd x hh (by decide) (by decide))
  have h22 : wt x.val ≠ 22 := by
    intro hh
    obtain ⟨R,hr,hm⟩ := residual_exists (k:=6) hk hd x hh (by decide) (by decide)
    have bound := ball_bound R hm
    rw [hr] at bound
    norm_num at bound
  have h26 : wt x.val ≠ 26 := by
    intro hh
    have h := (residual_bound (k:=6) hk hd x hn (by omega)).trans (effective_le C)
    rw [hh] at h
    norm_num [g] at h
  simp only [Finset.mem_insert,Finset.mem_singleton]
  change 14 ≤ wt x.val at lo
  change wt x.val ≤ 31 at hi
  omega
end Binary60.Distance14
