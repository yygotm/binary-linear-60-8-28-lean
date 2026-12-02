import Binary60.CubicBounds
import Binary60.LineBounds
import Binary60.Frame
import Binary60.PointMoment

namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

def ConditionalClaim : Prop := D14 → KT → Binary58.NoCode 60 8 28

theorem configurations (d14 : D14) (kt : KT) {C : BinaryCode 60} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 28) :
    ∃ E : BinaryCode 60, rank E=8 ∧ HasMinDistanceAtLeast E 28 ∧
      (∀ x:E, 4 ∣ hammingNorm x.val) ∧
      ((A E 3=10 ∧ A E 4=1) ∨ (12≤A E 3 ∧ A E 3≤19 ∧ A E 4=0)) ∧
      40<lines E Finset.univ ∧ lines E Finset.univ≤65 ∧
      ∃ p : Fin 60, Nonempty (Frame E p 3) := by
  obtain ⟨E,er,d,even⟩ := make_even (d:=14) C 0 hd (by decide)
  have r : rank E=8 := er.trans hk
  have four := four_divisible d14 r d even
  have cs := candidates_six kt r d four
  have b := (distribution r d four).2.2.2
  have lo : 40<lines E Finset.univ := by omega
  obtain ⟨p,hp⟩ := exists_pencil3 r d lo
  exact ⟨E,r,d,four,cs,lo,line_bound kt r d four,p,frame_of_degree hp⟩

theorem wordCount_sub {n} {C R : BinaryCode n} (le : R≤C) (w : ℕ) :
    wordCount R w≤wordCount C w := by
  classical
  let f := Submodule.inclusion le
  have inj := Submodule.inclusion_injective le
  let s := Finset.univ.filter (fun x:R => hammingNorm x.val=w)
  let t := Finset.univ.filter (fun x:C => hammingNorm x.val=w)
  have i : s.image f⊆t := by
    rintro _ hx; obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  have h := Finset.card_le_card i
  rw [Finset.card_image_of_injective _ inj] at h
  exact h

/-- The single second-moment consequence of the five-block check that
suffices to pass from (6) to (11). -/
theorem five_block_bound_weak (w8 : W8) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (p : Fin 60) (deg : 3≤valency C p)
    (cap : A C 4=0 → A (pointCut C p) 3≤2) :
    ((A C 3=10 ∧ A C 4=1) ∨ (12≤A C 3 ∧ A C 3≤14 ∧ A C 4=0)) ∧
    52≤lines C Finset.univ := by
  let R := pointCut C p
  have le : R≤C := by rintro _ ⟨x,h,rfl⟩; exact x.property
  have sub (i : ℕ) : A R i≤A C i := by exact_mod_cast wordCount_sub le (28+4*i)
  have s := point_moment hk hd four p
  change A R 2+3*A R 3+6*A R 4=16+2*valency C p at s
  have h2 := sub 2; have h4 := sub 4
  obtain ⟨_,_,a,b⟩ := distribution hk hd four
  rcases candidates_six_weak w8 hk hd four with h|h
  · omega
  · have hi : A R 3≤2 := cap h.2.2
    omega

theorem five_block_bound (kt : KT) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (p : Fin 60) (deg : 3≤valency C p)
    (cap : A C 4=0 → A (pointCut C p) 3≤2) :
    ((A C 3=10 ∧ A C 4=1) ∨ (12≤A C 3 ∧ A C 3≤14 ∧ A C 4=0)) ∧
    52≤lines C Finset.univ :=
  five_block_bound_weak (W8_of_KT kt) hk hd four p deg cap

end Binary60
