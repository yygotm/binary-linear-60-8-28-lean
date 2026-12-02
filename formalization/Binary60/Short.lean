import Binary60.Auxiliary
import Binary60.Distribution
namespace Binary60
open BinaryBasics CodeArithmetic Binary58
open scoped BigOperators Classical

noncomputable def copies (t : Word 6 → ℤ) (r : Word 6) : ℕ := if r=0 then 0 else (t r).toNat

private theorem copies_transform (t : Word 6 → ℤ) (tz : t 0 = -7)
    (nn : ∀ r, r≠0 → 0 ≤ t r) (p : Word 6) :
    walsh (fun r => (copies t r:ℤ)) p = walsh t p + 7 := by
  have pt (r : Word 6) : (copies t r:ℤ) = t r+(if r=0 then 7 else 0) := by
    by_cases h : r=0
    · subst r; simp [copies,tz]
    · simp [copies,h,Int.toNat_of_nonneg (nn _ h)]
  simp only [walsh,pt,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp [dot,sign]

private theorem walsh_at_zero {n : ℕ} (u : Word n → ℤ) : walsh u 0=∑ x,u x := by
  simp [walsh,dot,sign]

theorem weighted_eval {n : ℕ} (a : Word n → ℕ) (p : Word n) :
    2*((∑ r,a r*(dot p r).val : ℕ):ℤ) =
      (∑ r, (a r:ℤ)) - walsh (fun r => (a r:ℤ)) p := by
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,walsh,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro r _
  rw [signed_bit]; ring

/-- The six-dimensional shortened code has only weights 28,32,36.
Its weighted lift into length 15 is represented by column multiplicities. -/
theorem short_spectrum {C : BinaryCode 57} (hk : rank C=6) (hd : HasMinDistanceAtLeast C 28)
    (hf : full C) (four : ∀ x : C, 4 ∣ hammingNorm x.val) (x : C) (hx : x≠0) :
    0 ≤ excess x.val ∧ excess x.val ≤ 2 := by
  let e : Word 6 ≃ₗ[F] C := (Module.finBasisOfFinrankEq F C hk).equivFun.symm
  let f := C.subtype.comp e.toLinearMap
  let t : Word 6 → ℤ := sliceT f 0
  have te (r : Word 6) : t r=excess (e r).val := by simp [t,sliceT,f]
  have nonneg (r : Word 6) (hh : r≠0) : 0≤t r := by
    have low := hd _ (e r).property (fun h => hh (e.injective ((Subtype.ext h).trans e.map_zero.symm)))
    have hw := weight_eq (four (e r))
    rw [te]; omega
  have tz : t 0= -7 := by rw [te]; simp [excess_zero]
  have tr (p : Word 6) := slice_transform f (0:Word 57) (fun x => by simpa [f] using four (e x)) p
  have nz (j : Fin 57) : mask f j≠0 := by
    intro h; apply hf j; ext x
    have hh := eval_mask f j (e.symm x)
    change x.val j=0
    simpa [f,h,dot] using hh
  have zero : fiberSum f 0 0=0 := by simp [fiberSum,nz]
  have total : (∑ r,(copies t r:ℤ))=15 := by
    have h := tr 0
    change 8*walsh t 0=_ at h
    rw [if_pos rfl,zero] at h
    have a := copies_transform t tz nonneg 0
    rw [walsh_at_zero] at a
    norm_num1 at h
    omega
  have totalN : ∑ r,copies t r=15 := by exact_mod_cast total
  have hdots (p : Word 6) (hp : p≠0) :
      ((∑ r,copies t r*(dot p r).val : ℕ):ℤ)=4+4*fiberSum f 0 p := by
    have h := tr p
    change 8*walsh t p = _ at h
    rw [if_neg hp] at h
    have a := weighted_eval (copies t) p
    rw [total,copies_transform t tz nonneg] at a
    linarith only [a,h]
  have ge (p : Word 6) : 0 ≤ fiberSum f 0 p := by
    unfold fiberSum; apply Finset.sum_nonneg
    intro j _; split <;> simp [sign]
  have all (u : Word 6) := no_three (copies t) totalN (by
    intro p; by_cases h : p=0
    · subst p; simp [dot]
    · have eq := hdots p h
      have dvd : (4:ℤ) ∣ (∑ r,copies t r*(dot p r).val : ℕ) := ⟨1+fiberSum f 0 p,by omega⟩
      exact_mod_cast dvd) (by
    intro p h; have eq := hdots p h; have := ge p; omega) u
  let u := e.symm x
  have hu : u≠0 := by intro h; apply hx; simpa [u] using congrArg e h
  have lo := nonneg u hu
  have hi := all u
  simp only [copies,if_neg hu] at hi
  have eq : t u=excess x.val := by simp only [te,u,LinearEquiv.apply_symm_apply]
  omega
end Binary60
