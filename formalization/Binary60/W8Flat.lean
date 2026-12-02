import Binary60.W8Degree
import Binary60.W8Input
import Mathlib.LinearAlgebra.Dimension.Free
namespace Binary60.Low
open CodeArithmetic BinaryBasics
open scoped BigOperators Classical
abbrev Y := Word 5
abbrev X := Word 3

-- A nonempty finite subset of a binary vector space is an affine flat
-- precisely when it is closed under the sum of any three of its points.
def Flat (S : Finset Y) : Prop := ∀ a∈S, ∀ b∈S, ∀ c∈S, a+b+c∈S
def total (S : Finset Y) : Y := ∑ x ∈ S, x

theorem flat_inter {S T : Finset Y} (h : Flat S) (k : Flat T) : Flat (S∩T) := by
  intro a ha b hb c hc
  simp only [Finset.mem_inter] at ha hb hc ⊢
  exact ⟨h _ ha.1 _ hb.1 _ hc.1,k _ ha.2 _ hb.2 _ hc.2⟩

theorem doubleY (a : Y) : a+a=0 := by funext i; exact CharTwo.add_self_eq_zero _
theorem negY (a : Y) : -a=a := neg_eq_iff_add_eq_zero.mpr (doubleY a)
theorem cancelY (a b : Y) : a+(a+b)=b := by rw [←add_assoc,doubleY,zero_add]

noncomputable def direction (S : Finset Y) (h : Flat S) (a : Y) (ha : a∈S) : Submodule F Y where
  carrier := {u | a+u ∈ S}
  zero_mem' := by simpa using ha
  add_mem' := by
    intro u v hu hv
    have z := h a ha (a+u) hu (a+v) hv
    rw [cancelY,add_left_comm] at z; exact z
  smul_mem' := by
    intro r u hu
    rcases bitCases r with rfl|rfl <;> simp_all

theorem direction_card (S : Finset Y) (h : Flat S) (a : Y) (ha : a∈S) :
    Fintype.card (direction S h a ha) = S.card := by
  let e : direction S h a ha ≃ S :=
    {toFun := fun u => ⟨a+u.val,u.property⟩
     invFun := fun x => ⟨a+x.val,by change a+(a+x.val)∈S; simpa [cancelY] using x.property⟩
     left_inv := fun u => Subtype.ext (cancelY _ _)
     right_inv := fun x => Subtype.ext (cancelY _ _)}
  simpa using Fintype.card_congr e

theorem direction_preserves {S T : Finset Y} (h : Flat S) (k : Flat T) (a : Y) (ha : a∈S)
    (inc : S ⊆ T) {u : Y} (hu : u ∈ direction S h a ha) (y : Y) : y+u∈T ↔ y∈T := by
  have au := inc (show a+u∈S from hu)
  have step (x : Y) (hx : x∈T) : x+u∈T := by
    have q := k x hx a (inc ha) (a+u) au
    simpa only [add_assoc,cancelY] using q
  exact ⟨fun hy => by simpa only [add_assoc,doubleY,add_zero] using step _ hy,step _⟩

theorem flat_of_translate {S : Finset Y} (K : Submodule F Y) (a : Y)
    (h : ∀ y, y∈S ↔ y+a ∈ K) : Flat S := by
  intro x hx y hy z hz
  rw [h]
  have eq : x+y+z+a=(x+a)+(y+a)+(z+a) := by
    rw [show (x+a)+(y+a)+(z+a)=x+y+z+a+(a+a) by abel,doubleY,add_zero]
  exact eq ▸ K.add_mem (K.add_mem ((h x).mp hx) ((h y).mp hy)) ((h z).mp hz)

theorem total_union (S T : Finset Y) : total (S∪T)+total (S∩T)=total S+total T :=
  Finset.sum_union_inter

theorem total_two_ne {S : Finset Y} (h : S.card=2) : total S ≠ 0 := by
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp h
  simpa [total,ne,CodeArithmetic.add_eq_zero_iff_eq] using ne

theorem four_flat_iff {S : Finset Y} (h : S.card=4) : Flat S ↔ total S=0 := by
  constructor
  · intro f
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := Finset.card_eq_four.mp h
    have hit := f a (by simp) b (by simp) c (by simp)
    have neq (x y z : Y) (n : y≠z) : x+y+z ≠ x := by
      intro e; apply n; apply (CodeArithmetic.add_eq_zero_iff_eq _ _).mp
      exact add_left_cancel (a:=x) (show x+(y+z)=x+0 by simpa only [←add_assoc,add_zero] using e)
    have na := neq a b c bc
    have nb : a+b+c≠b := by simpa only [add_comm b a] using neq b a c ac
    have nc : a+b+c≠c := by simpa only [add_assoc,add_left_comm,add_comm] using neq c a b ab
    have eq : a+b+c=d := by simpa only [Finset.mem_insert,Finset.mem_singleton,na,nb,nc,false_or] using hit
    simpa [total,ab,ac,ad,bc,bd,cd,add_assoc] using (CodeArithmetic.add_eq_zero_iff_eq _ _).mpr eq
  · intro hz x hx y hy z hz'
    by_cases xy : x=y
    · subst y; simpa only [doubleY,zero_add] using hz'
    by_cases yz : y=z
    · subst z; simpa only [add_assoc,doubleY,add_zero] using hx
    by_cases xz : x=z
    · subst z; simpa only [add_comm x y,add_assoc,doubleY,add_zero] using hy
    let A : Finset Y := {x,y,z}
    have sub : A ⊆ S := by intro i hi; simp only [A,Finset.mem_insert,Finset.mem_singleton] at hi; rcases hi with rfl|rfl|rfl <;> assumption
    have ca : A.card=3 := by simp [A,xy,xz,yz]
    have one : (S \ A).card=1 := by rw [Finset.card_sdiff_of_subset sub,h,ca]
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp one
    have sm := Finset.sum_sdiff sub (f:=fun v : Y => v)
    rw [show ∑ v ∈ S,v = 0 from hz,hw] at sm
    have sa : (∑ v ∈ A,v)=x+y+z := by simp [A,xy,xz,yz,add_assoc]
    simp only [Finset.sum_singleton,sa] at sm
    have eq := (CodeArithmetic.add_eq_zero_iff_eq _ _).mp sm
    have mem : w∈S \ A := by simp [hw]
    rw [← eq]; exact (Finset.mem_sdiff.mp mem).1

end Binary60.Low
