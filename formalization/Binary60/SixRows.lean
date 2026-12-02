import Binary60.LastModes
namespace Binary60.Last
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

/-- At most one heavy mask is unassigned. Inversion at opposite vertices
forces the remaining odd coefficient of a six-row fiber to vanish. -/
theorem six_rows {H : Word 4 → ℤ} (nn : ∀ x,0≤H x) (mass : (∑ x,H x)=6)
    (un : ∀ z,hammingNorm z=1 → walsh H z=0)
    (pairs : ∀ z,hammingNorm z=2 → walsh H z=2 ∨ walsh H z= -2)
    (m : Word 4) (other : ∀ z,hammingNorm z=3 → z≠m → walsh H z=0) :
    walsh H ones=6 ∨ walsh H ones= -6 := by
  have pat : ∀ z:Word 4,sign (dot ones z)=
      (if hammingNorm z=1 ∨ hammingNorm z=3 then -1 else 1) := by decide
  have tri (z:Word 4) (t:hammingNorm z=3) : walsh H z=0 := by
    by_cases miss:z=m
    · have summand (a : Word 4) : walsh H a*sign (dot (0:Word 4) a)-walsh H a*sign (dot ones a)=
          (if a=z then 2*walsh H z else 0) := by
        rw [pat,show sign (dot (0:Word 4) a)=1 by simp [dot,sign],mul_one]
        by_cases h:a=z
        · simp [h,t]; ring
        by_cases u:hammingNorm a=1
        · simp [un a u,u,h]
        by_cases v:hammingNorm a=3
        · simp [other a v (by simpa [←miss] using h),h,u,v]
        simp [h,u,v]
      have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => summand a)
      rw [Finset.sum_sub_distrib] at eq
      change walsh (walsh H) 0-walsh (walsh H) ones=_ at eq
      rw [walsh_inversion,walsh_inversion] at eq
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at eq
      have b := FourBits.magnitude nn z; rw [mass] at b
      omega
    exact other z t miss
  have weights : ∀ z:Word 4,z=0 ∨ hammingNorm z=1 ∨ hammingNorm z=2 ∨ hammingNorm z=3 ∨ z=ones := by decide
  have pt (a:Word 4) : (walsh H a)^2=(if a=0 then 36 else 0)+(if hammingNorm a=2 then 4 else 0)+
      (if a=ones then (walsh H ones)^2 else 0) := by
    have ofull : hammingNorm ones=4 := by decide
    have nz : ones≠0 := by decide
    rcases weights a with rfl|h|h|h|rfl
    · simp [FourBits.walsh_zero,mass,Ne.symm nz]
    · have ne : a≠ones := by rintro rfl; omega
      have n : a≠0 := by rintro rfl; simp at h
      simp [h,ne,n,un a h]
    · have ne : a≠ones := by rintro rfl; omega
      have n : a≠0 := by rintro rfl; simp at h
      rcases pairs a h with e|e <;> simp [h,ne,n,e]
    · have ne : a≠ones := by rintro rfl; omega
      have n : a≠0 := by rintro rfl; simp at h
      simp [h,ne,n,tri a h]
    · simp [nz,ofull]
  have energies := parseval H
  rw [Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => pt a)] at energies
  have pairsum : (∑ a:Word 4,if hammingNorm a=2 then (4:ℤ) else 0)=24 := by decide
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,pairsum] at energies
  have lb := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => show H x≤(H x)^2 by
    by_cases e : H x=0; · simp [e]
    have pos := nn x; nlinarith [mul_nonneg pos (show 0≤H x-1 by omega)])
  rw [mass] at lb
  have b := FourBits.magnitude nn ones; rw [mass] at b
  by_contra! ne
  have less : walsh H ones≤5 ∧ -5≤walsh H ones := by omega
  nlinarith [mul_nonneg (show 0≤5-walsh H ones by omega) (show 0≤walsh H ones+5 by omega)]

end Binary60.Last
