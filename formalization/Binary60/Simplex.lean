import Binary60.ShortDistribution
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

/-- All four relevant shortening parameters at once.  The conclusion counts
the nonzero messages of weight 32, with all others of weight 28. -/
theorem short_simplex {n k : ℕ} {C : BinaryCode n} (hk : rank C=k)
    (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    (small : (k=4 ∧ effective C=53) ∨ (k=5 ∧ effective C=55) ∨
      (k=3 ∧ effective C=50) ∨ (k=3 ∧ effective C=49)) :
    (∀ x:C, x≠0 → hammingNorm x.val=28 ∨ hammingNorm x.val=32) ∧
    8*(wordCount C 32:ℤ)=2^k*((effective C:ℤ)-56)+56 := by
  have cap (x:C) : hammingNorm x.val≤32 := by
    rcases small with ⟨rfl,l⟩|⟨rfl,l⟩|⟨rfl,l⟩|⟨rfl,l⟩
    all_goals
      have b := max_weight hk hd x
      rw [l] at b; norm_num [g] at b; omega
  have supp (x:C) (hx:x≠0) : hammingNorm x.val=28 ∨ hammingNorm x.val=32 := by
    have lo := hd _ x.property (fun h => hx (Subtype.ext h))
    have dv := four x
    have hi := cap x
    omega
  refine ⟨supp,?_⟩
  let ws : Finset ℕ := {0,28,32}
  have w (x:C) : hammingNorm x.val∈ws := by
    by_cases h : x=0
    · simp [ws,h]
    simpa [ws] using (Or.inr (supp x h) : hammingNorm x.val=0 ∨ _)
  have sz : Fintype.card C=2^k := by rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=k from hk]; rfl
  have a := count_total C ws w
  have b := mean_weight C
  rw [sum_on_weights C ws w (fun w => (w:ℤ)),sz] at b
  simp [ws,hk,count_zero] at a b
  push_cast at b
  linarith only [a,b]

theorem unique_32 {n : ℕ} {C : BinaryCode n} (h : wordCount C 32=1) :
    ∃ v:C, v≠0 ∧ ∀ u:C, hammingNorm u.val=32 ↔ u=v := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (Finset.univ.filter (fun x:C => hammingNorm x.val=32)).card=1 from h)
  have hh (u:C) := Finset.ext_iff.mp hv u
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] at hh
  refine ⟨v,?_,hh⟩
  rintro rfl; have := (hh 0).mpr rfl; simp at this

/-- The whole zero slice and its fiber multiplicities follow from the single
weight-32 word by Walsh transformation, without finding a basis of a deficit code. -/
theorem unique_slice {k n : ℕ} {C : BinaryCode n} (e : Word k ≃ₗ[F] C)
    (v : Word k) (hn : v≠0) (w : ∀ x:Word k, x≠0 →
      hammingNorm (e x).val=if x=v then 32 else 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) :
    let f := C.subtype.comp e.toLinearMap
    (∀ x, sliceT f 0 x=(if x=0 then -7 else 0)+(if x=v then 1 else 0)) ∧
    ∀ ξ, ξ≠0 → 2^k * fiberSum f 0 ξ=8*(7-sign (dot ξ v)) := by
  let f := C.subtype.comp e.toLinearMap
  have pt (x : Word k) : sliceT f 0 x=(if x=0 then -7 else 0)+(if x=v then 1 else 0) := by
    by_cases hx : x=0
    · simp [hx,Ne.symm hn,sliceT,excess_zero]
    have h := w x hx
    change excess (0+f x)=_
    rw [zero_add]; change ((hammingNorm (e x).val:ℤ)-28)/4=_
    by_cases he : x=v <;> simp only [if_pos,if_neg,hx,he,hn,false_or] at h ⊢ <;> rw [h] <;> simp [he,hn,hx]
  refine ⟨pt,?_⟩
  intro ξ hξ
  have S := slice_transform f 0 (fun x => by rw [zero_add]; exact four (e x)) ξ
  rw [if_neg hξ] at S
  have eq : walsh (sliceT f 0) ξ= -7+sign (dot ξ v) := by
    simp only [walsh,pt,add_mul,ite_mul,zero_mul,one_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp [dot,sign]
  rw [eq] at S; linarith
end Binary60
