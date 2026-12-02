import Binary60.Slices
import Binary60.BlockMacWilliams
namespace Binary60
open BinaryBasics CodeArithmetic Binary58
open scoped BigOperators Classical

-- A short MacWilliams certificate for the length-12 obstruction in §3.
private def chosen : Finset ℕ := {0,3,4,7,8,11,12}
private theorem coeff12 : ∀ w : Fin 13, w.val%4 ≤ 1 →
    (∑ j ∈ chosen, kraw 12 w.val j) = if w.val=0 then 2016 else -32 := by decide

theorem no12 {C : BinaryCode 12} (hk : rank C=6)
    (hw : ∀ x : C, hammingNorm x.val % 4 ≤ 1) : False := by
  classical
  have cardC : Fintype.card C=64 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=6 from hk]; decide
  let row := fun j => ∑ x : C, kraw 12 (hammingNorm x.val) j
  have pos (j) : 0 ≤ row j := by dsimp [row]; rw [macWilliams]; positivity
  have point (x : C) : (∑ j ∈ chosen, kraw 12 (hammingNorm x.val) j) =
      if x=0 then (2016:ℤ) else -32 := by
    have b := (weight_le_effective x).trans (effective_le C)
    have t := coeff12 ⟨_,Nat.lt_succ_of_le b⟩ (hw x)
    simpa only [hammingNorm_eq_zero,Submodule.coe_eq_zero] using t
  have sum : ∑ j ∈ chosen, row j=0 := by
    dsimp [row]
    rw [Finset.sum_comm]; simp_rw [point]
    have const (x : C) : (if x=0 then (2016:ℤ) else -32) =
        (if x=0 then 2048 else 0)-32 := by split <;> decide
    simp_rw [const]
    simp [Finset.sum_sub_distrib,cardC]
  have hle := Finset.single_le_sum (s:=chosen) (fun j _ => pos j) (show 0∈chosen by decide)
  have zero : row 0=64 := by simp [row,kraw,cardC]
  omega

/-- A list of finitely many columns, indexed by any type, as an actual word. -/
def encodeColumns {k n : ℕ} (v : Fin n → Word k) : Word k →ₗ[F] Word n where
  toFun x j := dot x (v j)
  map_add' _ _ := funext fun _ => dot_add_left _ _ _
  map_smul' r x := by ext j; simp [dot,Finset.mul_sum,mul_assoc]

/-- Removing three copies of a column from the auxiliary [15,6] code
would give an injective length-12 code with weights 0 or 1 modulo 4. -/
theorem remove_three (g : Word 6 →ₗ[F] Word 12) (bit : Word 6 → F)
    (weight : ∀ x, 4 ∣ hammingNorm (g x)+3*(bit x).val)
    (pos : ∀ x, x≠0 → 4 ≤ hammingNorm (g x)+3*(bit x).val) : False := by
  have small (x) : (bit x).val ≤ 1 := by have h := (bit x).val_lt; change _ < 2 at h; omega
  have inj : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra h
    have hi := pos x h; rw [hx,hammingNorm_zero] at hi
    have := small x; omega
  apply no12 (C:=g.range)
  · rw [rank,LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]
  · rintro ⟨_,x,rfl⟩
    change hammingNorm (g x) % 4 ≤ 1
    have hh := weight x
    rcases (show (bit x).val=0 ∨ (bit x).val=1 by have := small x; omega) with z|z <;> rw [z] at hh <;> omega
/-- Realise given column multiplicities once. The proof only reindexes a sigma type. -/
theorem realize {k n : ℕ} (a : Word k → ℕ) (h : ∑ r,a r=n) :
    ∃ g : Word k →ₗ[F] Word n, ∀ x, hammingNorm (g x) = ∑ r, a r*(dot x r).val := by
  classical
  let e : (Σ r : Word k, Fin (a r)) ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using h)
  let v := fun j : Fin n => (e.symm j).1
  refine ⟨encodeColumns v,?_⟩
  intro x
  rw [norm_eq_sum]
  change (∑ j : Fin n,(dot x (e.symm j).1).val) = _
  rw [e.symm.sum_comp (fun j : Σ r : Word k,Fin (a r) => (dot x j.1).val)]
  simp [Fintype.sum_sigma]

theorem no_three (a : Word 6 → ℕ) (h : ∑ r,a r=15)
    (dv : ∀ p, 4 ∣ ∑ r, a r*(dot p r).val)
    (lo : ∀ p, p≠0 → 4 ≤ ∑ r, a r*(dot p r).val) (u : Word 6) : a u ≤ 2 := by
  classical
  by_contra! hn
  let b := fun r => a r - if r=u then 3 else 0
  have eq (r) : a r = b r + (if r=u then 3 else 0) := by
    by_cases hh : r=u <;> simp [b,hh] <;> omega
  have massB : ∑ r, b r = 12 := by
    conv at h => lhs; enter [2,r]; rw [eq r]
    rw [Finset.sum_add_distrib] at h
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
    omega
  obtain ⟨g,hg⟩ := realize b massB
  have w (p : Word 6) : (∑ r, a r*(dot p r).val)= hammingNorm (g p)+3*(dot p u).val := by
    conv_lhs => enter [2,r]; rw [eq r,add_mul]
    rw [Finset.sum_add_distrib,←hg]
    simp [ite_mul]
  apply remove_three g (fun x => dot x u)
  · intro x; rw [← w]; exact dv x
  · intro x hx; rw [← w]; exact lo x hx
end Binary60
