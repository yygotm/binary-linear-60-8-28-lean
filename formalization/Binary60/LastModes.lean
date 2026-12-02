import Binary60.FiberRows
namespace Binary60.Last
open BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem triple_unique {T : Word 3 → ℤ} (bound : ∀ x,0≤T x ∧ T x≤2)
    (sum : (∑ x,T x)=8) {a : Word 3} (na : a≠0) (hit : walsh T a=8 ∨ walsh T a= -8) :
    ∀ b,b≠0 → b≠a → walsh T b=0 := by
  have en := parseval T
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => show (T x)^2≤2*T x by
    have := bound x; nlinarith [mul_nonneg this.1 (sub_nonneg.mpr this.2)])
  rw [←Finset.mul_sum,sum] at hi
  have z := (FourBits.walsh_zero T).trans sum
  have terms (x:Word 3) : (if x=0 then (64:ℤ) else 0)+(if x=a then 64 else 0)≤(walsh T x)^2 := by
    by_cases hx:x=0; · simp [hx,Ne.symm na,z]
    by_cases ha:x=a; · subst x; rcases hit with v|v <;> simp [na,v]
    simp [hx,ha,sq_nonneg]
  let R := fun x:Word 3 => (walsh T x)^2-((if x=0 then (64:ℤ) else 0)+(if x=a then 64 else 0))
  have noneg (x) : 0≤R x := sub_nonneg.mpr (terms x)
  have mass : (∑ x,R x)=0 := by
    have nn := Finset.sum_nonneg (s:=Finset.univ) (fun x _ => noneg x)
    unfold R at nn ⊢
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at nn ⊢
    omega
  intro b bz ba
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => noneg x)).mp mass b (Finset.mem_univ _)
  simp [R,bz,ba] at this; exact this

private theorem cross_card : ∀ a b:Word 3,a≠0 → b≠0 → a≠b → ∀ i j:F,
    (Finset.univ.filter (fun x:Word 3 => dot a x=i ∧ dot b x=j)).card=2 := by
  have count : ∀ ab:Word 3 × Word 3, ∀ ij:F × F,
      ab.1=0 ∨ ab.2=0 ∨ ab.1=ab.2 ∨
      (Finset.univ.filter (fun x:Word 3 => dot ab.1 x=ij.1 ∧ dot ab.2 x=ij.2)).card=2 := by decide
  intro a b na nb ne i j
  simpa only [na,nb,ne,false_or] using count (a,b) (i,j)

theorem full_unique {T : Word 3 → ℤ} (bound : ∀ x,0≤T x ∧ T x≤4)
    (unique4 : ∀ x y,T x=4 → T y=4 → x=y)
    (sum : (∑ x,T x)=10) {a b : Word 3} (na : a≠0) (nb : b≠0)
    (wa : walsh T a=8 ∨ walsh T a= -8) (wb : walsh T b=8 ∨ walsh T b= -8) : a=b := by
  by_contra ab
  let side := fun (t : Word 3) (i : F) => ∑ x:Word 3,if dot t x=i then T x else 0
  have hit (t) (h : walsh T t=8 ∨ walsh T t= -8) : ∃ i:F, side t i=9 := by
    have coeff (x:Word 3) : T x*sign (dot t x)=
        (if dot t x=0 then T x else 0)-(if dot t x=1 then T x else 0) := by
      rcases (by decide : ∀ u:F,u=0 ∨ u=1) (dot t x) with h|h <;> simp [h,sign]
    have base (x : Word 3) : T x=(if dot t x=0 then T x else 0)+(if dot t x=1 then T x else 0) := by
      rcases (by decide : ∀ u:F,u=0 ∨ u=1) (dot t x) with h|h <;> simp [h]
    have v : walsh T t=side t 0-side t 1 := by unfold walsh side; simp_rw [coeff]; rw [Finset.sum_sub_distrib]
    have m := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => base x)
    rw [sum,Finset.sum_add_distrib] at m; change 10=side t 0+side t 1 at m
    rcases h with h|h; · exact ⟨0,by omega⟩
    exact ⟨1,by omega⟩
  obtain ⟨i,ai⟩ := hit a wa
  obtain ⟨j,bj⟩ := hit b wb
  let S := Finset.univ.filter (fun x:Word 3 => dot a x=i ∧ dot b x=j)
  have point (x : Word 3) : (if dot a x=i then T x else 0)+(if dot b x=j then T x else 0)≤
      T x+(if dot a x=i ∧ dot b x=j then T x else 0) := by
    have := (bound x).1; by_cases h : dot a x=i <;> by_cases g : dot b x=j <;> simp [h,g] <;> omega
  have tot := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => point x)
  simp only [Finset.sum_add_distrib,sum] at tot
  change side a i+side b j≤10+_ at tot
  rw [ai,bj,←Finset.sum_filter] at tot
  change 9+9≤10+∑ x∈S,T x at tot
  obtain ⟨x,y,xy,eq⟩ := Finset.card_eq_two.mp (cross_card a b na nb ab i j)
  change S=_ at eq
  rw [eq] at tot; simp [xy] at tot
  have xh := bound x; have yh := bound y
  exact xy (unique4 _ _ (by omega) (by omega))

def ones : Word 4 := fun _ => 1

theorem pair_residue {H : Word 4 → ℤ} (un : ∀ z,hammingNorm z=1 → walsh H z=0)
    (z : Word 4) (w : hammingNorm z=2) : 4∣walsh H z+(∑ x,H x) := by
  have chars : ∀ z:Word 4,hammingNorm z=2 → ∃ a b:Word 4,hammingNorm a=1 ∧ hammingNorm b=1 ∧
      ∀ x:Word 4,(4:ℤ)∣sign (dot z x)+1-sign (dot a x)-sign (dot b x) := by decide
  obtain ⟨a,b,ha,hb,g⟩ := chars z w
  have s := Finset.dvd_sum (s:=Finset.univ) (fun x _ => dvd_mul_of_dvd_right (g x) (H x))
  have exp (x:Word 4) : H x*(sign (dot z x)+1-sign (dot a x)-sign (dot b x))=
      H x*sign (dot z x)+H x-H x*sign (dot a x)-H x*sign (dot b x) := by ring
  simp_rw [exp] at s
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at s
  change 4∣walsh H z+(∑ x,H x)-walsh H a-walsh H b at s
  rw [un a ha,un b hb,sub_zero,sub_zero] at s
  exact s

theorem quotient_obstruction {T : Word 3 → ℤ} (bound : ∀ x,0≤T x ∧ T x≤4)
    (sum : (∑ x,T x)=10)
    (inner : ∀ a:Word 2,a≠0 → 3∣walsh T (Fin.cons 0 a))
    (outer : ∀ a:Word 2,8∣walsh T (Fin.cons 1 a)) : False := by
  let Q := Quotient.pairSum T
  let D := Quotient.pairDiff T
  have wt : walsh Q 0=10 := by
    rw [FourBits.walsh_zero,←sum]; exact (Quotient.sum_cons T).symm
  have even (x:Word 2) : 2∣D x := by
    have inv := walsh_inversion D x
    change (∑ a,walsh D a*sign (dot x a))=4*D x at inv
    have dvd := Finset.dvd_sum (s:=Finset.univ) (fun a _ => dvd_mul_of_dvd_left
      (show 8∣walsh D a by rw [show walsh D a=_ from (Quotient.transform_pair T a).2]; exact outer a) (sign (dot x a)))
    rw [inv] at dvd; omega
  have qval (x:Word 2) : Q x=4 := by
    have inv := walsh_inversion Q x
    change (∑ a,walsh Q a*sign (dot x a))=4*Q x at inv
    have rem := Finset.sum_erase_add (s:=Finset.univ) (fun a => walsh Q a*sign (dot x a)) (Finset.mem_univ 0)
    rw [inv,wt,show sign (dot x 0)=1 by simp [dot,sign],mul_one] at rem
    have dvd := Finset.dvd_sum (s:=Finset.univ.erase (0:Word 2)) (fun a h => dvd_mul_of_dvd_left
      (show 3∣walsh Q a by rw [show walsh Q a=_ from (Quotient.transform_pair T a).1]; exact inner a (Finset.mem_erase.mp h).1) (sign (dot x a)))
    have d := even x
    have h0 := bound (Fin.cons 0 x); have h1 := bound (Fin.cons 1 x)
    change 2∣T (Fin.cons 0 x)-T (Fin.cons 1 x) at d
    have val : Q x=T (Fin.cons 0 x)+T (Fin.cons 1 x) := rfl
    omega
  rw [FourBits.walsh_zero] at wt; simp [qval,Quotient.card_word] at wt

end Binary60.Last
