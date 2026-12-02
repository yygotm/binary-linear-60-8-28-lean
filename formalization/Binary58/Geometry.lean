import CodeArithmetic.Formulas

namespace Binary58
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

noncomputable abbrev rank {n : ℕ} (C : BinaryCode n) := Module.finrank F C
abbrev wt {n : ℕ} (x : Word n) := hammingNorm x

theorem residual_bound {n k d : ℕ} {C : BinaryCode n} (hk : rank C = k+1)
    (hd : HasMinDistanceAtLeast C d) (c : C) (hc : c ≠ 0) (hw : wt c.val < 2*d) :
    g k (d - wt c.val / 2) + wt c.val ≤ effective C := by
  have hdim := residual_dimension hd c hc hw
  have he := effective_residual c
  have hg := griesmer _ _ (residual_distance hd c)
  have h : rank (puncture c.val C).range = k := by unfold rank at *; omega
  rw [show Module.finrank F (puncture c.val C).range = k from h] at hg
  exact (Nat.add_le_add_right hg _).trans he

def readSites {n : ℕ} (C : BinaryCode n) (S : Finset (Fin n)) :
    C →ₗ[F] (S → F) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def shorten {n : ℕ} (C : BinaryCode n) (S : Finset (Fin n)) : BinaryCode n :=
  (readSites C S).ker.map C.subtype

theorem mem_shorten {n : ℕ} {C : BinaryCode n} {S : Finset (Fin n)} {x : Word n} :
    x ∈ shorten C S ↔ x ∈ C ∧ ∀ i ∈ S, x i = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, fun i hi => congrFun (show readSites C S y = 0 from hy) ⟨i,hi⟩⟩
  · rintro ⟨hx, hs⟩
    exact ⟨⟨x,hx⟩, funext (fun i => hs i.val i.property), rfl⟩

theorem rank_shorten {n : ℕ} (C : BinaryCode n) (S : Finset (Fin n)) :
    rank C ≤ rank (shorten C S) + S.card := by
  let f := readSites C S
  have hmap : rank (shorten C S) = Module.finrank F f.ker :=
    (Submodule.equivMapOfInjective C.subtype C.subtype_injective f.ker).finrank_eq.symm
  have he := f.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le f.range
  have hcard : Module.finrank F (S → F) = S.card := by simp
  unfold rank at *
  omega

theorem distance_shorten {n d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (S : Finset (Fin n)) : HasMinDistanceAtLeast (shorten C S) d :=
  fun x hx => hd x (mem_shorten.mp hx).1

theorem effective_away {n : ℕ} {C : BinaryCode n} (s : Finset (Fin n))
    (h : ∀ x : C, ∀ i ∈ s, x.val i = 0) : effective C + s.card ≤ n := by
  classical
  have he : effective C = (Finset.univ.filter fun i => ∃ x : C, x.val i ≠ 0).card := by
    simp only [effective, Finset.card_filter]
  rw [he]
  have hs : (Finset.univ.filter fun i => ∃ x : C, x.val i ≠ 0) ⊆ Finset.univ \ s := by
    intro i hi
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hx (h x i hm)⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ s)] at hh
  have hsn := Finset.card_le_univ s
  simp only [Finset.card_univ, Fintype.card_fin] at hh hsn
  omega

theorem griesmer_shorten {n d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (s t : Finset (Fin n)) (h : ∀ x : shorten C s, ∀ i ∈ t, x.val i = 0) :
    g (rank (shorten C s)) d + t.card ≤ n :=
  (Nat.add_le_add_right (griesmer _ _ (distance_shorten hd s)) _).trans (effective_away t h)

theorem g_mono_rank (d : ℕ) {i j : ℕ} (h : i ≤ j) : g i d ≤ g j d := by
  rw [g_sum, g_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros; omega)

theorem shorten_bound {n k d : ℕ} {C : BinaryCode n} (hk : rank C = k)
    (hd : HasMinDistanceAtLeast C d) (s t : Finset (Fin n))
    (h : ∀ x : shorten C s, ∀ i ∈ t, x.val i = 0) :
    g (k-s.card) d + t.card ≤ n := by
  have hr := rank_shorten C s
  exact (Nat.add_le_add_right (g_mono_rank _ (show k-s.card ≤ rank (shorten C s) by omega)) _).trans
    (griesmer_shorten hd s t h)

end Binary58
