import Binary60.SliceTable
import Binary60.ThreeBits
namespace Binary60
namespace Scalar
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

/-- For each frequency there are either zero, one or three active pair masks.
The triple mask is active precisely in the first case. -/
def Covers {α} [DecidableEq α] (s : Finset α) (P : Fin 3 → Finset α) (T : Finset α) : Prop :=
  (∀ i,P i⊆s) ∧ T⊆s ∧ ∀ a∈s,
    let n := ∑ i:Fin 3,if a∈P i then (1:ℤ) else 0
    (n=0 ∧ a∈T) ∨ (n=1 ∧ a∉T) ∨ (n=3 ∧ a∉T)

theorem census {α} [DecidableEq α] (s : Finset α) (P : Fin 3 → Finset α) (T : Finset α)
    (h : Covers s P T) :
    ∃ j:ℕ, (∀ i,j≤(P i).card) ∧
      (T.card:ℤ)=(s.card:ℤ)-(P 0).card-(P 1).card-(P 2).card+2*j := by
  classical
  let common := (P 0 ∩ P 1) ∩ P 2
  have sub (i : Fin 3) : common⊆P i := by
    intro a ha; obtain ⟨ab,c⟩ := Finset.mem_inter.mp ha; obtain ⟨a0,a1⟩ := Finset.mem_inter.mp ab
    exact Fin.cases a0 (Fin.cases a1 (Fin.cases c (fun i => Fin.elim0 i))) i
  let val := fun (S : Finset α) (x : α) => if x∈S then (1:ℤ) else 0
  have card (S : Finset α) (hs : S⊆s) : (∑ x∈s,val S x)=(S.card:ℤ) := by
    dsimp only [val]; rw [←Finset.sum_filter]; have eq : s.filter (fun x => x∈S)=S := by ext; simp +contextual [hs]
    rw [eq]; simp
  have pt (x : α) (hx : x∈s) :
      val T x=1-val (P 0) x-val (P 1) x-val (P 2) x+2*val common x := by
    have c := h.2.2 x hx
    simp only [Fin.sum_univ_three] at c
    have mem : x∈common ↔ x∈P 0 ∧ x∈P 1 ∧ x∈P 2 := by simp [common,and_assoc]
    dsimp only [val]; rw [if_congr mem rfl rfl]
    by_cases a : x∈P 0 <;> by_cases b : x∈P 1 <;> by_cases d : x∈P 2 <;>
      by_cases t : x∈T <;> simp [a,b,d,t] at c ⊢
  have tot := Finset.sum_congr rfl pt
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,mul_one,card _ h.2.1,card _ (h.1 0),card _ (h.1 1),card _ (h.1 2),
    card _ ((sub 0).trans (h.1 0))] at tot
  exact ⟨common.card,fun i => Finset.card_le_card (sub i),tot⟩

theorem high_from_sides (T : Word 3 → Word 4 → ℤ) (K : Word 3 → Finset (Word 3))
    (spec : ∀ z,Spectrum (T z) (K z))
    (par : ∀ z, ∃ l b,∀ x,(T z x:F)=parity l b x)
    (lo : ∀ i x,0≤T (ThreeBits.pair i) x ∧ T (ThreeBits.pair i) x≤2)
    (sideMass : ∀ i,(∑ x,T (ThreeBits.pair i) x)=10)
    (bounds : ∀ x,0≤T ThreeBits.triple x ∧ T ThreeBits.triple x≤4)
    (total : (∑ x,T ThreeBits.triple x)=18)
    (covi : Covers (Finset.univ.erase 0) (fun i => K (ThreeBits.pair i)) (K ThreeBits.triple))
    (covo : Covers Finset.univ (fun i => exterior (T (ThreeBits.pair i))) (exterior (T ThreeBits.triple)))
    (noc : number (T ThreeBits.triple) 4=0) : number (T ThreeBits.triple) 3≤2 := by
  by_contra! n
  have side (i:Fin 3) : ∃ a:Fin 4, CosetCounts.side a=
      (((K (ThreeBits.pair i)).card:ℤ),((exterior (T (ThreeBits.pair i))).card:ℤ)) := by
    obtain ⟨l,b,p⟩ := par (ThreeBits.pair i)
    exact side_row (spec _) (lo i) (sideMass i) p
  choose v hv using side
  obtain ⟨j,js,ci⟩ := census _ _ _ covi
  obtain ⟨y,ys,co⟩ := census _ _ _ covo
  have sz : (Finset.univ.erase (0:Word 3)).card=7 := by simp [Finset.card_erase_of_mem,Quotient.card_word]
  rw [sz] at ci
  rw [Finset.card_univ,Quotient.card_word] at co
  let U := T ThreeBits.triple
  let A := K ThreeBits.triple
  have boundK : (A.card:ℤ)≤4 := by
    have eq := Quotient.invert_three (Quotient.pairSum U) A (spec _).nz 18
      ((quotient_total _).trans total) (quotient_spectrum (spec _)) 0
    simp [dot,sign] at eq
    have nn : 0≤Quotient.pairSum U (0:Word 3) := add_nonneg (bounds _).1 (bounds _).1
    omega
  have fs : (exterior U).card≤8 := (Finset.card_le_univ _).trans (by rw [Quotient.card_word]; decide)
  have js' (i) : (j:ℤ)≤(CosetCounts.side (v i)).1 := by rw [hv]; dsimp; exact_mod_cast js i
  have ys' (i) : (y:ℤ)≤(CosetCounts.side (v i)).2 := by rw [hv]; dsimp; exact_mod_cast ys i
  have cs := CosetCounts.spectrum_covered (I:=7-(A.card:ℤ)) (F:=((exterior U).card:ℤ))
    (v 0) (v 1) (v 2) j y (le_min (js' 0) (le_min (js' 1) (js' 2)))
    (le_min (ys' 0) (le_min (ys' 1) (ys' 2)))
    (by rw [hv,hv,hv]; change 7-((K ThreeBits.triple).card:ℤ)=_; omega)
    (by rw [hv,hv,hv]; exact co)
    (by constructor <;> omega) (by constructor <;> omega)
  obtain ⟨l,b,p⟩ := par ThreeBits.triple
  have bad := high_row (spec _) bounds total p (Or.inl noc) cs (by omega)
  omega
end Scalar
end Binary60
