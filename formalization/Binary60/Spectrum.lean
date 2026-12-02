import Binary60.Local
import Binary60.Reduction
namespace Binary60
open BinaryBasics CodeArithmetic Binary58
open scoped BigOperators Classical

theorem coordinate_one {n : ℕ} {C : BinaryCode n} {c : C} (h : c≠0) : ∃ j, c.val j≠0 := by
  by_contra! hn
  exact h (Subtype.ext (funext hn))

theorem pair_sums_nonneg {n : ℕ} {C : BinaryCode n} (t : C → ℤ)
    (ht : ∀ x : C, x≠0 → 0≤t x) (c : C) (j : Fin n) (hj : c.val j≠0) :
    let P := (half C j).erase 0
    0 ≤ (∑ x ∈ P, t x*t (x+c)) ∧ 0 ≤ (∑ x ∈ P, t x*t (x+c)*(t x+t (x+c))) := by
  let P := (half C j).erase 0
  have nonneg (x : C) (hx : x∈P) : 0≤t x ∧ 0≤t (x+c) := by
    have h : x≠0 ∧ x∈half C j := Finset.mem_erase.mp hx
    have hz : x.val j=0 := (Finset.mem_filter.mp h.2).2
    refine ⟨ht _ h.1,ht _ ?_⟩
    intro e
    have ev : x.val j+c.val j=0 := congrArg (fun y : C => y.val j) e
    exact hj (by simpa only [hz,zero_add] using ev)
  constructor
  · exact Finset.sum_nonneg fun x hx => mul_nonneg (nonneg x hx).1 (nonneg x hx).2
  · apply Finset.sum_nonneg
    intro x hx
    obtain ⟨a,b⟩ := nonneg x hx
    exact mul_nonneg (mul_nonneg a b) (add_nonneg a b)

theorem excess_bounds {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) (c : C) (hc : c≠0) :
    0 ≤ excess c.val ∧ excess c.val ≤ 4 := by
  have lo (x : C) (hx : x≠0) : 0≤excess x.val := by
    have hw := hd _ x.property (fun h => hx (Subtype.ext h))
    have := weight_eq (four x)
    omega
  obtain ⟨j,hj⟩ := coordinate_one hc
  have hp := projective hk hd
  have a := (local_pair hk hp.1 hp.2 four c j hj).1
  have b := (pair_sums_nonneg (fun x : C => excess x.val) lo c j hj).1
  rw [a] at b
  change 0 ≤ 40-9*excess c.val at b
  exact ⟨lo c hc,by omega⟩

theorem line_positive {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) : 0 < lines C Finset.univ := by
  by_contra! h
  have le := lines_nonneg C Finset.univ
  have hz : lines C Finset.univ=0 := by omega
  let t := fun x : C => excess x.val
  have p := projective hk hd
  have bounds (c : C) (hc : c≠0) : 0 ≤ t c ∧ t c ≤ 4 := excess_bounds hk hd four c hc
  have top (c : C) (hc : c≠0) : t c ≤ 2 := by
    obtain ⟨j,hj⟩ := coordinate_one hc
    have a := (local_pair hk p.1 p.2 four c j hj).2
    have b := (pair_sums_nonneg t (fun x hx => (bounds x hx).1) c j hj).2
    change (∑ x ∈ (half C j).erase 0, t x*t (x+c)*(t x+t (x+c))) = _ at a
    rw [a,hz] at b
    change 0 ≤ 7*(t c)^2-81*t c+168+0-4*lines C (outside c.val) at b
    have L := lines_nonneg C (outside c.val)
    by_contra! hn
    obtain hh|hh : t c=3 ∨ t c=4 := by have := bounds c hc; omega
    all_goals rw [hh] at b; omega
  obtain ⟨a,b,f⟩ := global hk p.1 p.2 four
  rw [hz] at f
  have point (x : C) : (t x)^3-3*(t x)^2+2*t x=if x=0 then -504 else 0 := by
    by_cases h : x=0
    · subst x; norm_num [t,excess_zero]
    rw [if_neg h]
    have lo := (bounds x h).1
    have hi := top x h
    interval_cases t x <;> decide
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => point x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,t,a,b,f] at s
  simp at s
end Binary60
