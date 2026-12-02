import Binary60.FourBits
namespace Binary60
namespace ThreeBits
open BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192

def unit (i : Fin 3) : Word 3 := Pi.single i 1
def triple : Word 3 := fun _ => 1
def pair (i : Fin 3) : Word 3 := triple+unit i

private theorem bit_congruence : ∀ a x : Word 3, (4:ℤ) ∣
    sign (dot a x)-(1+∑ i:Fin 3,((a i).val:ℤ)*(sign (x i)-1)) := by decide

private theorem unit_eval (i : Fin 3) (x : Word 3) : dot (unit i) x=x i := by simp [unit,dot,Pi.single_apply]

theorem coeff_dvd (f : Word 3 → ℤ) (tot : (∑ x,f x)=4)
    (units : ∀ i,walsh f (unit i)=0) (a : Word 3) : (4:ℤ) ∣ walsh f a := by
  have coordinate (i : Fin 3) : (∑ x,f x*(sign (x i)-1))= -4 := by
    have h := units i
    simp only [walsh,unit_eval] at h
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,h,tot]; decide
  have div := Finset.dvd_sum (s:=Finset.univ) (fun x _ => dvd_mul_of_dvd_right (bit_congruence a x) (f x))
  simp only [mul_sub,mul_add,mul_one,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib] at div
  have reorder : (∑ x,∑ i:Fin 3,f x*((a i).val*(sign (x i)-1)))=
      -4*∑ i:Fin 3,((a i).val:ℤ) := by
    rw [Finset.sum_comm,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    calc
      _ = ∑ x,((a i).val:ℤ)*(f x*(sign (x i)-1)) := by apply Finset.sum_congr rfl; intro x _; ring
      _ = _ := by rw [←Finset.mul_sum,coordinate]; ring
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at reorder
  rw [tot,reorder] at div
  unfold walsh; omega

def active (f : Word 3 → ℤ) (a : Word 3) : ℤ := if walsh f a=0 then 0 else 1

private theorem mask_shapes : ∀ a : Word 3, a=0 ∨ a=triple ∨ (∃ i,a=unit i) ∨ (∃ i,a=pair i) := by decide

set_option maxHeartbeats 1200000 in
theorem four_row_spectra {f : Word 3 → ℤ} (non : ∀ x,0≤f x) (tot : (∑ x,f x)=4)
    (units : ∀ i,walsh f (unit i)=0) :
    (∀ a,walsh f a=0 ∨ walsh f a=4 ∨ walsh f a= -4) ∧
    ((∑ i,active f (pair i))=0 ∧ active f triple=1 ∨
     (∑ i,active f (pair i))=1 ∧ active f triple=0 ∨
     (∑ i,active f (pair i))=3 ∧ active f triple=0) := by
  have tr (a) : walsh f a=0 ∨ walsh f a=4 ∨ walsh f a= -4 := by
    have d := coeff_dvd f tot units a
    have b := FourBits.magnitude non a
    rw [tot] at b; omega
  refine ⟨tr,?_⟩
  have closed (a b) (ha : walsh f a≠0) (hb : walsh f b≠0) : walsh f (a+b)≠0 := by
    rcases tr a with t|t|t
    · contradiction
    · rw [FourBits.extreme_product non (s:=1) (Or.inl rfl) (by rw [tot,t]; decide) b]; simpa
    · rw [FourBits.extreme_product non (s:= -1) (Or.inr rfl) (by rw [tot,t]; decide) b]; simpa
  have notboth (i) (h : walsh f (pair i)≠0) : walsh f triple=0 := by
    by_contra ht
    have hne := closed (pair i) triple h ht
    have add : ∀ i:Fin 3, pair i+triple=unit i := by decide
    exact hne ((congrArg (walsh f) (add i)).trans (units i))
  have complete (i j k : Fin 3) (eq : pair i+pair j=pair k) (hi : walsh f (pair i)≠0)
      (hj : walsh f (pair j)≠0) : walsh f (pair k)≠0 := eq ▸ closed _ _ hi hj
  have c01 := complete 0 1 2 (by decide)
  have c12 := complete 1 2 0 (by decide)
  have c02 := complete 0 2 1 (by decide)
  have notall (h : ∀ i,walsh f (pair i)=0) : walsh f triple≠0 := by
    intro ht
    have all (a : Word 3) : walsh f a=if a=0 then 4 else 0 := by
      by_cases az : a=0
      · simp [az,FourBits.walsh_zero,tot]
      rw [if_neg az]
      rcases mask_shapes a with zz|zz|⟨i,zz⟩|⟨i,zz⟩
      · exact (az zz).elim
      · rw [zz]; exact ht
      · rw [zz]; exact units i
      · rw [zz]; exact h i
    have inv := walsh_inversion f 0
    rw [FourBits.walsh_zero] at inv
    simp_rw [all] at inv
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at inv; omega
  have single (w:Word 3) : active f w=0 ∨ active f w=1 := by unfold active; split <;> simp
  have nz (w:Word 3) : active f w=1 ↔ walsh f w≠0 := by unfold active; split_ifs with h <;> simp [h]
  have zz (w:Word 3) : active f w=0 ↔ walsh f w=0 := by unfold active; split <;> simp_all
  have exclusions (i) : active f (pair i)=1 → active f triple=0 := fun h => (zz _).mpr (notboth i ((nz _).mp h))
  have abh : active f (pair 0)=1 → active f (pair 1)=1 → active f (pair 2)=1 :=
    fun a b => (nz _).mpr (c01 ((nz _).mp a) ((nz _).mp b))
  have ach : active f (pair 0)=1 → active f (pair 2)=1 → active f (pair 1)=1 :=
    fun a b => (nz _).mpr (c02 ((nz _).mp a) ((nz _).mp b))
  have bch : active f (pair 1)=1 → active f (pair 2)=1 → active f (pair 0)=1 :=
    fun a b => (nz _).mpr (c12 ((nz _).mp a) ((nz _).mp b))
  have noempty : active f (pair 0)=0 → active f (pair 1)=0 → active f (pair 2)=0 → active f triple=1 := by
    intro a b c; apply (nz _).mpr; apply notall; intro i
    apply (zz _).mp
    exact Fin.cases a (Fin.cases b (Fin.cases c (fun i => Fin.elim0 i))) i
  have e0 := exclusions 0; have e1 := exclusions 1; have e2 := exclusions 2
  have a0 := single (pair 0); have a1 := single (pair 1); have a2 := single (pair 2)
  rw [Fin.sum_univ_three]
  clear * - e0 e1 e2 abh ach bch noempty a0 a1 a2
  omega

theorem positive_extreme {f : Word 3 → ℤ} (non : ∀ x,0≤f x) (tot : (∑ x,f x)=4)
    (zero : 0<f 0) (a : Word 3) : walsh f a≠ -4 := by
  intro h
  have eq : (∑ x,f x*(1+sign (dot a x)))=0 := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib,tot]; rw [←walsh,h]; decide
  have nn (x) : 0≤f x*(1+sign (dot a x)) := by
    apply mul_nonneg (non x); rcases FourBits.sign_cases (dot a x) with e|e <;> omega
  have at0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nn x)).mp eq 0 (Finset.mem_univ _)
  simp [dot,sign] at at0; omega
end ThreeBits
end Binary60
