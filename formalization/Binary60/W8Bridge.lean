import Binary60.W8Input
import Mathlib.LinearAlgebra.Projection
namespace Binary60
open BinaryBasics CodeArithmetic Binary58
open scoped BigOperators Classical

def splitWords (m n : ℕ) : Word (m+n) ≃ₗ[F] (Word m × Word n) where
  toFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv p := by ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem period_mass_dvd {m s : ℕ} {f : Word m → F} (h : HasPeriods f s) : 2^s ∣ mass f := by
  obtain ⟨L,inj,per⟩ := h
  obtain ⟨T,ht⟩ := L.range.exists_isCompl
  let e := Submodule.prodEquivOfIsCompl L.range T ht
  let g (p : L.range × T) := f p.2.val
  have eq (p : L.range × T) : f (e p) = g p := by
    obtain ⟨⟨_,u,rfl⟩,t⟩ := p
    change f (L u+t.val)=f t.val
    rw [add_comm,per]
  have mm := mass_equiv e.toEquiv.symm g (f:=f) (fun x => by simpa using eq (e.symm x))
  have rank := LinearMap.finrank_range_of_inj inj
  have card : Fintype.card L.range=2^s := by
    rw [Module.card_eq_pow_finrank (K:=F),rank,Module.finrank_fin_fun]; rfl
  rw [mm]
  unfold mass
  rw [Fintype.sum_prod_type]
  simp only [g,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
  exact dvd_mul_right _ _

theorem weights8_of_W8 (w8 : W8) (f : Word 8 → F) (d : degreeLE 3 f)
    (lo : 0<mass f) (hi : mass f<64) : mass f=32 ∨ mass f=48 ∨ mass f=56 := by
  rcases w8 f d lo hi with h|⟨h,_⟩|⟨h,_⟩
  · have := period_mass_dvd h; norm_num1 at this; omega
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem weights6_of_W8 (w8 : W8) (f : Word 6 → F) (d : degreeLE 3 f)
    (lo : 0<mass f) (hi : mass f<16) : mass f ∈ ({8,12,14} : Finset ℕ) := by
  let e := splitWords 2 6
  let L := (LinearMap.snd F (Word 2) (Word 6)).comp e.toLinearMap
  let g (p : Word 2 × Word 6) := f p.2
  have mm : mass (f ∘ L) = 4 * mass f := by
    rw [mass_equiv e.toEquiv g (f:=f ∘ L) (fun _ => rfl)]
    simp [mass,Fintype.sum_prod_type,g,Word,Fintype.card_fun,F]
  have h := weights8_of_W8 w8 (f ∘ L) (degree_comp L.toAddMonoidHom 3 d) (by omega) (by omega)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem periods_of_W8 (w8 : W8) {C : BinaryCode 60} (hk : rank C=8)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    (hp : 0<mass (fun x:C => cubic x.val)) (hl : mass (fun x:C => cubic x.val)<64) :
    let q := fun x:C => cubic x.val
    (mass q=32 ∧ HasPeriods q 5) ∨ (mass q=48 ∧ HasPeriods q 3) ∨ (mass q=56 ∧ HasPeriods q 1) := by
  let e : Word 8 ≃ₗ[F] C := (Module.finBasisOfFinrankEq F C hk).equivFun.symm
  let q := fun x:C => cubic x.val
  let t := q ∘ e
  have d : degreeLE 3 t := degree_comp e.toLinearMap.toAddMonoidHom 3 (cubic_degree four)
  have me : mass t=mass q := mass_equiv e.toEquiv q fun _ => rfl
  have transfer {s} (h : HasPeriods t s) : HasPeriods q s := by
    obtain ⟨L,inj,per⟩ := h
    refine ⟨e.toLinearMap.comp L,e.injective.comp inj,?_⟩
    intro y u; obtain ⟨x,rfl⟩ := e.surjective y
    change q (e x+e (L u))=q (e x)
    rw [←map_add]; exact per x u
  change (mass q=32 ∧ _) ∨ (mass q=48 ∧ _) ∨ (mass q=56 ∧ _)
  change 0<mass q at hp
  change mass q<64 at hl
  rcases w8 t d (by omega) (by omega) with h|⟨m,h⟩|⟨m,h⟩
  · have := period_mass_dvd h; norm_num1 at this
    exact Or.inl ⟨by omega,transfer h⟩
  · exact Or.inr (Or.inl ⟨me.symm.trans m,transfer h⟩)
  · exact Or.inr (Or.inr ⟨me.symm.trans m,transfer h⟩)

set_option maxRecDepth 16384 in
theorem W8_of_KT (kt : KT) : W8 := by
  intro f d hp hl
  obtain ⟨a,forms⟩ := kt 8 (Or.inr rfl) f d hp hl
  have lift {g : Word 8→F} (eq : ∀ x,f x=g (a x)) {s} (hs : s≤8)
      (h : ∀ x u,g (x+tailMap s hs u)=g x) : HasPeriods f s := by
    let j := a.linear.symm.toLinearMap.comp (tailMap s hs)
    refine ⟨j,a.linear.symm.injective.comp (tail_injective s hs),?_⟩
    intro x u
    have af := a.map_vadd x (j u)
    change a (j u+x)=a.linear (j u)+a x at af
    rw [eq,eq,add_comm,af,add_comm]; simpa [j] using h (a x) u
  rcases forms with first|second
  · obtain ⟨μ,lo,sz,eq⟩ := first
    have mm := mass_equiv a.toEquiv _ eq
    rcases (show μ=1 ∨ μ=2 ∨ μ=3 by omega) with rfl|rfl|rfl
    · exact Or.inl (lift eq (by decide : 5≤8) (paired_period _ (by decide)))
    · exact Or.inr (Or.inl ⟨mm.trans (by decide : mass (pairedForm (m:=8) 2 (by decide))=48),lift eq (by decide : 3≤8) (paired_period _ (by decide))⟩)
    · exact Or.inr (Or.inr ⟨mm.trans (by decide : mass (pairedForm (m:=8) 3 (by decide))=56),lift eq (by decide : 1≤8) (paired_period _ (by decide))⟩)
  · obtain ⟨sz,eq⟩ := second
    have mm := mass_equiv a.toEquiv _ eq
    exact Or.inr (Or.inr ⟨mm.trans (by decide : mass (twoCubics (m:=8) (by decide))=56),lift eq (by decide : 1≤8) second_period⟩)

end Binary60
