import Binary60.KT
import Binary60.ShortDistribution
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

/-- Embed the last s message coordinates as free translation directions. -/
noncomputable def tailMap (s : ℕ) (hs : s≤8) : Word s →ₗ[F] Word 8 where
  toFun x i := if h : 8 ≤ (i : ℕ) + s then x ⟨i.val-(8-s),by have := i.isLt; omega⟩ else 0
  map_add' x y := by ext i; by_cases h : 8 ≤ (i : ℕ) + s <;> simp [h]
  map_smul' a x := by ext i; by_cases h : 8 ≤ (i : ℕ) + s <;> simp [h]

theorem tail_injective (s : ℕ) (hs : s≤8) : Function.Injective (tailMap s hs) := by
  intro x y h
  funext i
  have e := congrFun h (⟨8-s+i.val,by have := i.isLt; omega⟩ : Fin 8)
  have hh : 8 ≤ 8-s+i.val+s := by omega
  simpa [tailMap,hh] using e

theorem paired_period {μ s} (hs : s≤8) (hm : 2*μ+1≤8-s) (x : Word 8) (u : Word s) :
    pairedForm μ (by omega) (x+tailMap s hs u)=pairedForm μ (by omega) x := by
  have bit (i : Fin 8) (hi : i.val<8-s) : (x+tailMap s hs u) i=x i := by
    have hh : ¬8 ≤ i.val+s := by omega
    simp [tailMap,hh]
  unfold pairedForm
  rw [bit _ (by dsimp; omega)]
  congr 1; apply Finset.sum_congr rfl
  intro j _
  rw [bit _ (by dsimp; have := j.isLt; omega),bit _ (by dsimp; have := j.isLt; omega)]

theorem second_period (x : Word 8) (u : Word 1) :
    twoCubics (by decide) (x+tailMap 1 (by decide) u)=twoCubics (by decide) x := by
  simp [twoCubics,tailMap]

def HasPeriods {V : Type*} [AddCommGroup V] [Module F V] (q : V → F) (s : ℕ) : Prop :=
  ∃ f : Word s →ₗ[F] V, Function.Injective f ∧ ∀ x u, q (x+f u)=q x

private theorem pull_period {V : Type*} [AddCommGroup V] [Module F V]
    {q : V → F} {g : Word 8 → F} (e : Word 8 ≃ₗ[F] V)
    (a : Word 8 ≃ᵃ[F] Word 8) (he : ∀ x,q (e x)=g (a x))
    {s} (hs : s≤8) (h : ∀ x u, g (x+tailMap s hs u)=g x) : HasPeriods q s := by
  let f := e.toLinearMap.comp (a.linear.symm.toLinearMap.comp (tailMap s hs))
  refine ⟨f,e.injective.comp (a.linear.symm.injective.comp (tail_injective s hs)),?_⟩
  intro y u
  obtain ⟨x,rfl⟩ := e.surjective y
  change q (e x+e (a.linear.symm (tailMap s hs u)))=q (e x)
  rw [←map_add,he,he]
  have af := a.map_vadd x (a.linear.symm (tailMap s hs u))
  change a (a.linear.symm (tailMap s hs u)+x)=a.linear (a.linear.symm (tailMap s hs u))+a x at af
  rw [add_comm x,af,LinearEquiv.apply_symm_apply,add_comm]
  exact h _ _

set_option maxRecDepth 16384 in
theorem small_cubic_periods (kt : KT) {C : BinaryCode 60} (hk : rank C=8)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    (hp : 0<mass (fun x:C => cubic x.val)) (hl : mass (fun x:C => cubic x.val)<64) :
    let q := fun x:C => cubic x.val
    (mass q=32 ∧ HasPeriods q 5) ∨ (mass q=48 ∧ HasPeriods q 3) ∨
    (mass q=56 ∧ HasPeriods q 1) := by
  let e : Word 8 ≃ₗ[F] C := (Module.finBasisOfFinrankEq F C hk).equivFun.symm
  let q := fun x:C => cubic x.val
  let t := q ∘ e
  have d : degreeLE 3 t := degree_comp e.toLinearMap.toAddMonoidHom 3 (cubic_degree four)
  have me : mass t=mass q := mass_equiv e.toEquiv q (fun _ => rfl)
  obtain ⟨a,h|h⟩ := kt 8 (Or.inr rfl) t d (me.symm ▸ hp) (me.symm ▸ hl)
  · obtain ⟨μ,lo,sz,he⟩ := h
    have m := mass_equiv a.toEquiv _ he
    change mass t=_ at m
    rw [me] at m
    rcases (show μ=1 ∨ μ=2 ∨ μ=3 by omega) with rfl|rfl|rfl
    · exact Or.inl ⟨m.trans (by decide : mass (pairedForm (m:=8) 1 (by decide))=32),pull_period e a he (by decide : 5≤8) (paired_period _ (by decide))⟩
    · exact Or.inr (Or.inl ⟨m.trans (by decide : mass (pairedForm (m:=8) 2 (by decide))=48),pull_period e a he (by decide : 3≤8) (paired_period _ (by decide))⟩)
    · exact Or.inr (Or.inr ⟨m.trans (by decide : mass (pairedForm (m:=8) 3 (by decide))=56),pull_period e a he (by decide : 1≤8) (paired_period _ (by decide))⟩)
  · obtain ⟨sz,he⟩ := h
    have m := mass_equiv a.toEquiv _ he
    change mass t=_ at m
    rw [me] at m
    exact Or.inr (Or.inr ⟨m.trans (by decide : mass (twoCubics (m:=8) (by decide))=56),pull_period e a he (by decide : 1≤8) second_period⟩)
end Binary60
