import Binary60.D14Intersections
import Mathlib.Data.Finset.Powerset

namespace Binary60.Distance14
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private def outside {n : ℕ} (c : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => c i=0

private def holes {n : ℕ} (c x : Word n) : Finset (Fin n) :=
  (outside c).filter fun i => x i=0

private theorem outside_size {n : ℕ} (c : Word n) : (outside c).card + wt c = n := by
  simpa only [outside,wt,hammingNorm,Finset.card_univ,Fintype.card_fin] using
    (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => c i=0))

private theorem holes_size {n : ℕ} {C : BinaryCode n} (c x : C) :
    (holes c.val x.val).card + wt (puncture c.val C x) = (outside c.val).card := by
  have eq : (Finset.univ.filter fun j => puncture c.val C x j ≠ 0) =
      ((outside c.val).filter fun j => x.val j ≠ 0) := by
    ext i
    by_cases h : c.val i=0 <;> simp [puncture,outside,h]
  change _ + (Finset.univ.filter _).card = _
  rw [eq]
  exact Finset.card_filter_add_card_filter_not _

-- The three-weight bound on any set containing the supports of a and b.
private theorem three_on {n : ℕ} (a b : Word n) (S : Finset (Fin n))
    (ha : ∀ i ∉ S, a i=0) (hb : ∀ i ∉ S, b i=0) :
    wt a + wt b + wt (a+b) ≤ 2*S.card := by
  simp only [wt,norm_eq_sum,Pi.add_apply,← Finset.sum_add_distrib]
  have bit : ∀ x y : F, x.val+y.val+(x+y).val ≤ 2 := by decide
  calc
    _ ≤ ∑ i : Fin n, if i∈S then 2 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i∈S
      · simpa only [if_pos hi] using bit (a i) (b i)
      · simp [hi,ha i hi,hb i hi]
    _ = _ := by simp [Finset.sum_ite_mem,Nat.mul_comm]

private theorem supported_away {n : ℕ} {C : BinaryCode n} (c x : C)
    (P : Finset (Fin n)) (hp : P ⊆ holes c.val x.val) :
    ∀ i ∉ outside c.val \ P, puncture c.val C x i=0 := by
  intro i hi
  by_cases hc : c.val i=0
  · have ho : i ∈ outside c.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
    have ip : i∈P := by by_contra h; exact hi (Finset.mem_sdiff.mpr ⟨ho,h⟩)
    have hx := (Finset.mem_filter.mp (hp ip)).2
    simp [puncture,hx,hc]
  · simp [puncture,hc]

-- Projected words have distance at least four. A zero difference of images
-- is impossible: a nonzero difference in the kernel would equal c.
private theorem projected_separation {C : BinaryCode 31} (hd : HasMinDistanceAtLeast C 14)
    (c x y : C) (wc : wt c.val=20) (dxy : wt (x.val+y.val)=16) :
    4 ≤ wt (puncture c.val C x + puncture c.val C y) := by
  have ne : x+y≠c := by
    intro h
    have eq : wt (x.val+y.val)=wt c.val := congrArg (fun z : C => wt z.val) h
    omega
  have low := distance_add hd ne
  have pair := projected_pair c (x+y)
  change wt (x.val+y.val) + wt ((x+y).val+c.val) = wt c.val + 2*wt (puncture c.val C (x+y)) at pair
  rw [map_add] at pair
  omega

set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
theorem packing {C : BinaryCode 31} (hk : rank C=7) (hd : HasMinDistanceAtLeast C 14)
    (even : ∀ x : C, 2 ∣ wt x.val) (many : 3 < wordCount C 20) : wordCount C 20 ≤ 19 := by
  obtain ⟨c,wc⟩ := count_pos.mp (show 0 < wordCount C 20 by omega)
  change wt c.val=20 at wc
  let words := Finset.univ.filter (fun x : C => wt x.val=20)
  let rest := words.erase c
  let O := outside c.val
  have co : O.card=11 := by have := outside_size c.val; change (outside c.val).card=11; omega
  have memc : c∈words := by simp only [words,Finset.mem_filter,Finset.mem_univ,true_and,wc]
  have cr : rest.card+1=wordCount C 20 := Finset.card_erase_add_one memc
  have data (x : C) (hx : x ∈ rest) :
      wt x.val=20 ∧ wt (puncture c.val C x)=8 ∧ (holes c.val x.val).card=3 := by
    obtain ⟨ne,hw⟩ := Finset.mem_erase.mp hx
    have wx : wt x.val=20 := by simpa only [words,Finset.mem_filter,Finset.mem_univ,true_and] using hw
    have ds := all_intersections12 hk hd even many wx wc ne
    have h := projected_pair c x
    change wt x.val + wt (x.val+c.val) = wt c.val + 2*wt (puncture c.val C x) at h
    have hsize := holes_size c x
    change (outside c.val).card=11 at co
    exact ⟨wx,by omega,by omega⟩
  let pairs (x : C) := (holes c.val x.val).powersetCard 2
  have disj : (rest : Set C).PairwiseDisjoint pairs := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro P hPx hPy
    obtain ⟨px,sz⟩ := Finset.mem_powersetCard.mp hPx
    obtain ⟨py,_⟩ := Finset.mem_powersetCard.mp hPy
    obtain ⟨wx,rx,_⟩ := data x hx
    obtain ⟨wy,ry,_⟩ := data y hy
    have ds := projected_separation hd c x y wc (all_intersections12 hk hd even many wx wy ne)
    have bound := three_on _ _ (O \ P) (supported_away c x P px) (supported_away c y P py)
    have po : P ⊆ O := px.trans (Finset.filter_subset _ _)
    rw [Finset.card_sdiff_of_subset po,co,sz] at bound
    omega
  have sub : rest.biUnion pairs ⊆ O.powersetCard 2 := by
    intro P hP
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨px,sz⟩ := Finset.mem_powersetCard.mp hx
    exact Finset.mem_powersetCard.mpr ⟨px.trans (Finset.filter_subset _ _),sz⟩
  have upper := Finset.card_le_card sub
  rw [Finset.card_biUnion disj,Finset.card_powersetCard,co] at upper
  have each (x : C) (hx : x∈rest) : (pairs x).card=3 := by
    change ((holes c.val x.val).powersetCard 2).card=3
    rw [Finset.card_powersetCard, (data x hx).2.2]
    decide
  have total : ∑ x ∈ rest, (pairs x).card = rest.card*3 := by
    calc
      _ = ∑ _x ∈ rest, 3 := Finset.sum_congr rfl each
      _ = _ := by simp
  rw [total] at upper
  have num : Nat.choose 11 2=55 := by decide
  omega

end Binary60.Distance14
