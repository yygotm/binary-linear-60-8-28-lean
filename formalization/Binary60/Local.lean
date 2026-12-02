import Binary60.Moments
import Binary58.LocalMoments
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private theorem cancel_twice {n : ℕ} {C : BinaryCode n} (x c : C) : x+c+c = x := by
  have bit : ∀ a b : F, a+b+b=a := by decide
  exact Subtype.ext (funext (fun i => bit _ _))

private theorem sum_without_zero {n : ℕ} {C : BinaryCode n} (j : Fin n) (f : C → ℤ) :
    (∑ x ∈ (half C j).erase 0, f x) + f 0 = ∑ x ∈ half C j, f x :=
  Finset.sum_erase_add _ _ (by simp [half])


theorem local_pair {C : BinaryCode 60} (hk : rank C=8) (hf : full C) (hi : Function.Injective (column C))
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) (c : C) (j : Fin 60) (hj : c.val j≠0) :
    let t := fun x : C => excess x.val
    let P := (half C j).erase 0
    (∑ x ∈ P, t x*t (x+c))=40-9*t c ∧
    (∑ x ∈ P, t x*t (x+c)*(t x+t (x+c)))=7*(t c)^2-81*t c+168+
      lines C Finset.univ-4*lines C (outside c.val) := by
  let t := fun x : C => excess x.val
  let s := outside c.val
  let R := fun x : C => signed s x.val
  let T := fun x : C => t x+t (x+c)
  let B := half C j
  let P := B.erase 0
  change (∑ x ∈ P, t x*t (x+c)) = _ ∧ (∑ x ∈ P, t x*t (x+c)*(t x+t (x+c))) = _
  have cardC : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=8 from hk]; decide
  have cardB : (B.card : ℤ)=128 := by
    have h := split_sum c j hj (fun _ => 1)
    change (∑ _x : C, (1:ℤ)) = ∑ _x ∈ B, (1+1:ℤ) at h
    simp only [Finset.sum_const,Finset.card_univ,cardC,nsmul_eq_mul] at h
    omega
  have nout : (s.card:ℤ)=32-4*t c := by
    have hh := outside_card c.val
    have hw := weight_eq (four c)
    change (outside c.val).card + hammingNorm c.val=60 at hh
    dsimp [s,t]; omega
  have hR (x : C) : R x=4-4*T x := by
    have ha := weight_eq (four x)
    have hb := weight_eq (four (x+c))
    change (hammingNorm (x.val+c.val):ℤ)=_ at hb
    dsimp [R,s,T,t]
    rw [signed_outside]
    change 60-(hammingNorm x.val:ℤ)-(hammingNorm (x.val+c.val):ℤ)=4-4*(excess x.val+excess (x+c).val)
    linarith only [ha,hb]
  have hsym (x : C) : R (x+c)=R x := by
    rw [hR,hR]; simp only [T,cancel_twice]; ring
  have halves (f : ℤ→ℤ) : ∑ x : C, f (R x) = 2 * ∑ x ∈ B, f (R x) := by
    rw [split_sum c j hj]; simp only [hsym, Finset.sum_add_distrib, two_mul,B]
  have v1 := halves (fun v => v)
  have v2 := halves (fun v => v^2)
  have v3 := halves (fun v => v^3)
  change (∑ x : C, signed s x.val) = _ at v1
  change (∑ x : C, (signed s x.val)^2) = _ at v2
  change (∑ x : C, (signed s x.val)^3) = _ at v3
  rw [signed_first hf] at v1
  rw [signed_second,dup_zero hi,hk,nout] at v2
  rw [third_by_lines_on hf,hk] at v3
  obtain ⟨e1,e2,e3⟩ := shift_power B R T 4 4 hR
  change 0 = 2*(∑ x ∈ B,R x) at v1
  change 2^8*((32-4*t c)+2*0) = 2*(∑ x ∈ B,(R x)^2) at v2
  change 2^8*(6*lines C s) = 2*(∑ x ∈ B,(R x)^3) at v3
  rw [e1,cardB] at v1
  rw [e2,cardB] at v2
  rw [e3,cardB] at v3
  obtain ⟨_,g2,g3⟩ := global hk hf hi four
  have sq (x : C) : (T x)^2 = ((t x)^2+(t (x+c))^2) + 2*(t x*t (x+c)) := by dsimp [T]; ring
  have cu (x : C) : (T x)^3 = ((t x)^3+(t (x+c))^3) +
      3*(t x*t (x+c)*(t x+t (x+c))) := by dsimp [T]; ring
  have ss := split_sum c j hj (fun x => (t x)^2)
  have sc := split_sum c j hj (fun x => (t x)^3)
  change (∑ x : C, (excess x.val)^2) = ∑ x ∈ B, ((t x)^2+(t (x+c))^2) at ss
  change (∑ x : C, (excess x.val)^3) = ∑ x ∈ B, ((t x)^3+(t (x+c))^3) at sc
  rw [g2] at ss
  rw [g3] at sc
  have hh2 : (∑ x ∈ B, (T x)^2) = (304) +
      2*∑ x ∈ B, t x*t (x+c) := by
    simp_rw [sq]; rw [Finset.sum_add_distrib,← ss,← Finset.mul_sum]
  have hh3 : (∑ x ∈ B, (T x)^3) = (392-3*lines C Finset.univ) +
      3*∑ x ∈ B, t x*t (x+c)*(t x+t (x+c)) := by
    simp_rw [cu]; rw [Finset.sum_add_distrib,← sc,← Finset.mul_sum]
  rw [hh2] at v2
  rw [hh2,hh3] at v3
  have p2 := sum_without_zero j (fun x : C => t x*t (x+c))
  have p3 := sum_without_zero j (fun x : C => t x*t (x+c)*(t x+t (x+c)))
  have zero : t 0 = -7 := excess_zero 60
  simp only [zero,zero_add] at p2 p3
  change (∑ x ∈ P, t x*t (x+c)) + -7*t c = ∑ x ∈ B, t x*t (x+c) at p2
  change (∑ x ∈ P, t x*t (x+c)*(t x+t (x+c))) + -7*t c*(-7+t c) =
    ∑ x ∈ B, t x*t (x+c)*(t x+t (x+c)) at p3
  change _ = 40 - 9*t c ∧
         _ = 7*(t c)^2-81*t c+168+lines C Finset.univ-4*lines C s
  constructor <;> nlinarith only [p2,p3,v1,v2,v3]

end Binary60
