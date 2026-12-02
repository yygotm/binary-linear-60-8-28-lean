import Binary60.FiberRows
import Binary60.Scalar
import Binary60.ThreeSpectra
namespace Binary60
namespace Last
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem positive_extreme {k} {f : Word k → ℤ} (nn : ∀ x,0≤f x) (zero : 0<f 0) (z : Word k) :
    walsh f z≠ -(∑ x,f x) := by
  intro h
  have e : (∑ x,(f x*(1+sign (dot z x))))=0 := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib]; rw [←walsh,h]; ring
  have non (x) : 0≤f x*(1+sign (dot z x)) := by
    apply mul_nonneg (nn x); rcases FourBits.sign_cases (dot z x) with h|h <;> omega
  have at0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => non x)).mp e 0 (Finset.mem_univ _)
  simp [dot,sign] at at0; omega

private theorem two_kernels : ∀ a b:Word 3, ∃ x:Word 3,x≠0 ∧ dot a x=0 ∧ dot b x=0 := by decide

/-- The nonzero frequencies with a given normal cannot number two. -/
theorem normal_capacity (T : Word 3 → ℤ) (nn : ∀ x,0≤T x) (sum : (∑ x,T x)=9)
    (K : Finset (Word 3)) (n0 : 0∉K) (spec : ∀ a, a≠0 → walsh T a=1-8*(if a∈K then 1 else 0)) :
    K.card≤1 := by
  let S := Finset.univ.erase (0:Word 3)
  have sub : K⊆S := fun a h => Finset.mem_erase.mpr ⟨fun eq => n0 (eq ▸ h),Finset.mem_univ _⟩
  have inv (x:Word 3) : 8*T x=9+(if x=0 then 8 else 0)-1-8*∑ a∈K,sign (dot a x) := by
    let f := fun a:Word 3 => walsh T a*sign (dot a x)
    have h := walsh_inversion T x
    change (∑ a,walsh T a*sign (dot x a))=8*T x at h
    simp_rw [dot_comm x _] at h
    have erase := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ 0)
    change (∑ a∈S,f a)+f 0=∑ a,walsh T a*sign (dot a x) at erase
    rw [h,show f 0=9 by simp [f,FourBits.walsh_zero,sum,dot,sign]] at erase
    have point (a:Word 3) (ha:a∈S) : f a=sign (dot a x)-8*(if a∈K then sign (dot a x) else 0) := by
      dsimp only [f]; rw [spec a (Finset.mem_erase.mp ha).1]; split_ifs <;> ring
    have e := Finset.sum_congr rfl point
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter] at e
    have keep : S.filter (fun a => a∈K)=K := by ext; simp +contextual [sub]
    rw [keep,Quotient.sum_nonzero_sign] at e
    norm_num1 at e
    linarith only [e,erase]
  have o := inv 0; simp [dot,sign] at o
  have hi : K.card≤2 := by have := nn 0; omega
  by_contra! ne
  obtain ⟨a,b,ab,h⟩ := Finset.card_eq_two.mp (show K.card=2 by omega)
  obtain ⟨x,nx,ax,bx⟩ := two_kernels a b
  have v := inv x; rw [h] at v; simp [ab,nx,ax,bx,sign] at v
  have := nn x; omega

theorem seven_rows (T : Word 4 → Word 3 → ℤ) (H : Word 3 → Word 4 → ℤ)
    (nn : ∀ a x,0≤H a x) (rowMass : ∀ a, a≠0 → (∑ x,H a x)=7)
    (trans : ∀ z a, a≠0 → walsh (T z) a= -walsh (H a) z)
    (light : ∀ z, z≠0 → hammingNorm z≤2 → ∀ x,T z x=deltaZero x)
    (high : ∀ z,3≤hammingNorm z → (∀ x,0≤T z x) ∧ (∑ x,T z x)=9) : False := by
  let G := fun a x => H a x+deltaZero x
  have mass (a) (na:a≠0) : (∑ x,G a x)=8 := by
    dsimp only [G]; rw [Finset.sum_add_distrib,rowMass a na]; simp [deltaZero]
  have pos (a x) : 0≤G a x := by dsimp only [G,deltaZero]; have := nn a x; split <;> omega
  have at0 (a) : 0<G a 0 := by have := nn a 0; simp [G,deltaZero]; omega
  have link (a z) (nz:a≠0) : walsh (T z) a=1-walsh (G a) z := by
    rw [trans z a nz,show walsh (G a) z=_ from walsh_add_delta (H a) z]; ring
  have witness (a : Word 3) (na:a≠0) : ∃ z,3≤hammingNorm z ∧ walsh (G a) z=8 ∧
      ∀ w,w≠0 → w≠z → walsh (G a) w=0 := by
    have low (w:Word 4) (nw:w≠0) (h:hammingNorm w≤2) : walsh (G a) w=0 := by
      have eq : T w=deltaZero := funext (light w nw h)
      have lt := link a w na; rw [eq,walsh_delta] at lt; omega
    obtain ⟨z,wt,s,other⟩ := FourBits.array_spectrum (pos a) (mass a na) low
    have ne := positive_extreme (pos a) (at0 a) z; rw [mass a na] at ne
    exact ⟨z,wt,by omega,other⟩
  let S := Finset.univ.erase (0:Word 3)
  let f := fun u:S => Classical.choose (witness u.val (Finset.mem_erase.mp u.property).1)
  have props (u:S) : 3≤hammingNorm (f u) ∧ walsh (G u.val) (f u)=8 ∧
      ∀ w,w≠0 → w≠f u → walsh (G u.val) w=0 :=
    Classical.choose_spec (witness u.val (Finset.mem_erase.mp u.property).1)
  have inj : Function.Injective f := by
    intro a b eq
    let z := f a
    let K := S.filter (fun u => walsh (G u) z=8)
    have nz : z≠0 := by intro e; have hh := (props a).1; change 3≤hammingNorm z at hh; simp [e] at hh
    have s (u:Word 3) (nu:u≠0) : walsh (T z) u=1-8*(if u∈K then 1 else 0) := by
      let v:S := ⟨u,Finset.mem_erase.mpr ⟨nu,Finset.mem_univ _⟩⟩
      rw [link u z nu]
      by_cases h : z=f v
      · have w : walsh (G u) z=8 := h ▸ (props v).2.1
        simp [K,S,nu,w]
      · have w := (props v).2.2 z nz h
        change walsh (G u) z=0 at w; simp [K,S,nu,w]
    have hi := high z (props a).1
    have cap := normal_capacity (T z) hi.1 hi.2 K (by simp [K,S]) s
    have am : a.val∈K := Finset.mem_filter.mpr ⟨a.property,(props a).2.1⟩
    have bm : b.val∈K := Finset.mem_filter.mpr ⟨b.property,show walsh (G b.val) (f a)=8 by rw [eq]; exact (props b).2.1⟩
    exact Subtype.ext ((Finset.card_le_one.mp cap) _ am _ bm)
  let R := Finset.univ.filter (fun z:Word 4 => 3≤hammingNorm z)
  have maps : Finset.univ.image f⊆R := by rintro _ hm; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(props u).1⟩
  have less := Finset.card_le_card maps
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] at less
  have r : R.card=5 := by decide
  have s : S.card=7 := by simp [S,Finset.card_erase_of_mem,Quotient.card_word]
  omega
end Last
end Binary60
