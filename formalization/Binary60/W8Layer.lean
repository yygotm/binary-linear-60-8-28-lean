import Binary60.W8Five
import Binary60.W8Bridge
namespace Binary60.Low
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical

def delta (x : X) : F := if x=0 then 1 else 0
def model (q : Fin 3 → Y → F) (b : Y→F) (z : X×Y) : F :=
  delta z.1 + dot z.1 (fun i => q i z.2) + b z.2

def activeSet (q : Fin 3→Y→F) : Finset Y :=
  Finset.univ.filter fun y => (fun i => q i y) ≠ (0:X)

theorem layer_weight (a : X) (v : F) : mass (fun x : X => delta x + dot x a + v) =
    if a=0 then (if v=0 then 1 else 7) else (if v=0 then 5 else 3) := by
  let f := fun x : X => delta x + dot x a + v
  have sw := signed_weight f
  change (∑ x, sign (f x)) = (2:ℤ)^3-2*(∑ x, ((f x).val:ℤ)) at sw
  have eq (x : X) : sign (f x) = (sign (dot x a)-(if x=0 then 2 else 0))*sign v := by
    by_cases h : x=0
    · subst x; rcases bitCases v with rfl|rfl <;> simp [f,delta,dot,sign,CharTwo.add_self_eq_zero]
    · simp [f,delta,h,sign_add]
  simp_rw [eq] at sw
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,char_orthogonal] at sw
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at sw
  have mc : (mass f:ℤ)= ∑ x,((f x).val:ℤ) := by simp [mass]
  rw [←mc] at sw
  change mass f=_
  rcases bitCases v with vv|vv <;> by_cases ha : a=0 <;> simp only [vv,ha,if_pos,if_neg,zero_ne_one,one_ne_zero,sign,OfNat.zero_ne_ofNat,↓reduceIte] at sw ⊢ <;> norm_num at sw <;> omega

theorem layer_total (q : Fin 3→Y→F) (b : Y→F) :
    mass (model q b) = 32 + 2*(activeSet q).card + 2*(activeSet q \ supp b).card +
      6*(supp b \ activeSet q).card := by
  let T := activeSet q
  let B := supp b
  have line (y : Y) : mass (fun x : X => model q b (x,y)) =
      1 + 2*(if y∈T then 1 else 0) + 2*(if y∈T \ B then 1 else 0) + 6*(if y∈B \ T then 1 else 0) := by
    change mass (fun x : X => delta x+dot x (fun i => q i y)+b y)=_
    rw [layer_weight]
    by_cases h : (fun i => q i y)=(0:X) <;> by_cases k : b y=0 <;> simp [T,B,activeSet,supp,h,k]
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _ => line y)
  have count (S : Finset Y) : (∑ y : Y,if y∈S then 1 else 0)=S.card := by simp
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at eq
  unfold mass; rw [Fintype.sum_prod_type,Finset.sum_comm]; exact eq

theorem model_period {q : Fin 3→Y→F} {b : Y→F} (K : Submodule F Y)
    {s : ℕ} (sz : s ≤ Module.finrank F K)
    (hq : ∀ u∈K, ∀ i y, q i (y+u)=q i y) (hb : ∀ u∈K,∀ y,b (y+u)=b y) :
    HasPeriods (model q b) s := by
  have rk : Module.finrank F (Word s) ≤ Module.finrank F K := by simpa [Word] using sz
  obtain ⟨L,inj⟩ := (finrank_le_iff_exists_linearMap.mp rk)
  let j := (LinearMap.inr F X Y).comp (K.subtype.comp L)
  refine ⟨j,?_,?_⟩
  · intro a b e; exact inj (Subtype.ext (congrArg Prod.snd e))
  · rintro ⟨x,y⟩ v
    change delta (x+0)+dot (x+0) (fun i => q i (y+(L v).val))+b (y+(L v).val)=_
    simp only [add_zero,hq _ (L v).property,hb _ (L v).property]; rfl

end Binary60.Low
