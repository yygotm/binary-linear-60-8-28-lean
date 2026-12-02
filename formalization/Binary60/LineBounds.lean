import Binary60.Intersections
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem line_degrees_weak (w8 : W8) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) {i j k} (h : IsLine C i j k) :
    let d := valency C i+valency C j+valency C k
    d=6 ∨ d=7 ∨ d=8 ∨ d=10 := by
  have sd := short_on_line_weak w8 hk hd four h
  have no := intersection_number hk hd h
  dsimp only at sd no ⊢
  omega

theorem line_degrees (kt : KT) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) {i j k} (h : IsLine C i j k) :
    let d := valency C i+valency C j+valency C k
    d=6 ∨ d=7 ∨ d=8 ∨ d=10 :=
  line_degrees_weak (W8_of_KT kt) hk hd four h

private theorem sum_le3 {n : ℕ} {f g : Fin n → Fin n → Fin n → ℤ}
    (h : ∀ i j k, f i j k≤g i j k) :
    (∑ i,∑ j,∑ k,f i j k) ≤ ∑ i,∑ j,∑ k,g i j k :=
  Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => h i j k)))

theorem line_bound (kt : KT) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) : lines C Finset.univ≤65 := by
  let d := valency C
  let L := lineIndicator C
  have h (i j k : Fin 60) : (d i+d j+d k)*L i j k≤10*L i j k := by
    by_cases hl : IsLine C i j k
    · have p := line_degrees kt hk hd four hl
      have e : L i j k=1 := if_pos hl
      rw [e]; dsimp only [d] at *; omega
    · rw [show L i j k=0 from if_neg hl]; simp
  have upper := sum_le3 h
  have inc := incidence (projective hk hd).1 d
  change (∑ p,d p*d p)=∑ i,∑ j,∑ k,(d i+d j+d k)*L i j k at inc
  rw [←inc] at upper
  simp only [←Finset.mul_sum] at upper
  change (∑ p,d p*d p)≤10*lines C Finset.univ at upper
  have convex (p : Fin 60) : 7*d p-12≤d p*d p := by
    rcases le_or_gt (d p) 3 with a|a
    · nlinarith only [mul_nonneg (show 0≤3-d p by omega) (show 0≤4-d p by omega)]
    · nlinarith only [mul_nonneg (show 0≤d p-3 by omega) (show 0≤d p-4 by omega)]
  have lo := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => convex p)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at lo
  have t := total_valency (projective hk hd).1
  change (∑ p,d p)=_ at t
  omega

theorem exists_pencil4_weak (w8 : W8) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (hb : 52≤lines C Finset.univ) :
    ∃ p,4≤(pencil C p).card := by
  by_contra! no
  let d := valency C
  let small := fun p : Fin 60 => if d p≤2 then (1:ℤ) else 0
  let L := lineIndicator C
  have cap (p) : d p≤3 := by have := no p; dsimp [d,valency]; omega
  have every (i j k : Fin 60) : L i j k≤(small i+small j+small k)*L i j k := by
    by_cases hl : IsLine C i j k
    · have p := line_degrees_weak w8 hk hd four hl
      have e : L i j k=1 := if_pos hl
      rw [e,mul_one]; dsimp only [small,d]
      have a := cap i; have b := cap j; have c := cap k
      dsimp only [d] at a b c
      split_ifs <;> omega
    · rw [show L i j k=0 from if_neg hl]; simp
  have touch := sum_le3 every
  have inc := incidence (projective hk hd).1 small
  change (∑ p,small p*d p)=∑ i,∑ j,∑ k,(small i+small j+small k)*L i j k at inc
  rw [←inc] at touch
  change lines C Finset.univ≤∑ p,small p*d p at touch
  have per (p) : small p*d p≤2*small p ∧ d p+small p≤3 := by
    dsimp only [small]; split_ifs <;> have := cap p <;> constructor <;> linarith
  have s₁ := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => (per p).1)
  have s₂ := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => (per p).2)
  rw [←Finset.mul_sum] at s₁
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s₂
  have t := total_valency (projective hk hd).1
  change (∑ p,d p)=_ at t
  omega

theorem exists_pencil4 (kt : KT) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (hb : 52≤lines C Finset.univ) :
    ∃ p,4≤(pencil C p).card :=
  exists_pencil4_weak (W8_of_KT kt) hk hd four hb
end Binary60
