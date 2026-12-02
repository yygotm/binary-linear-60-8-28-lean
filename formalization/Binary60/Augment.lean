import Binary60.Fibers
import Binary60.Quotient
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem dot_ext {k} {a b : Word k} (h : ∀ x,dot x a=dot x b) : a=b := by
  ext i; simpa [dot,Pi.single_apply] using h (Pi.single i 1)

def dotLin {k} (a : Word k) : Word k →ₗ[F] F where
  toFun x := dot x a
  map_add' x y := dot_add_left _ _ _
  map_smul' r x := by simp [dot,Finset.mul_sum,mul_assoc]

theorem mult_bound {k n d} (f : Word (k+1) →ₗ[F] Word n) (inj : Function.Injective f)
    (dist : HasMinDistanceAtLeast f.range d) (a : Word (k+1)) (nz : a≠0) :
    mult f a+g k d≤effective f.range := by
  classical
  let e := LinearEquiv.ofInjective f inj
  let l := (dotLin a).comp e.symm.toLinearMap
  have rank : Binary58.rank f.range=k+1 := by rw [Binary58.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]
  have val (x : Word (k+1)) : l (e x)=dot x a := by change dot (e.symm (e x)) a=_; rw [e.symm_apply_apply]
  have non : l≠0 := by
    intro h; apply nz; apply dot_ext
    intro x; rw [←val,h]; simp [dot]
  have fibers : (Finset.univ.filter (fun j => lincol f.range j=l))=
      Finset.univ.filter (fun j => mask f j=a) := by
    ext j; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro eq; apply dot_ext; intro x
      rw [←eval_mask f j,←val]; exact DFunLike.congr_fun eq (e x)
    · intro eq; ext y; obtain ⟨x,rfl⟩ := e.surjective y
      change f x j=l (e x); rw [val,eval_mask,eq]
  by_cases pos : (Finset.univ.filter (fun j => lincol f.range j=l)).Nonempty
  · have b := fiber_bound rank dist l non pos
    rwa [fibers] at b
  · rw [fibers,Finset.not_nonempty_iff_eq_empty] at pos
    have b := griesmer f.range d dist
    change g (Binary58.rank f.range) d≤_ at b
    rw [rank] at b
    have mono := (g_mono_rank d (Nat.le_succ k)).trans b
    simp [mult,pos,mono]

def augment {k n} (f : Word k →ₗ[F] Word n) (y : Word n) : Word (k+1) →ₗ[F] Word n where
  toFun x := x 0 • y+f (Fin.tail x)
  map_add' a b := by
    change (a 0+b 0) • y+f (Fin.tail a+Fin.tail b)=_
    rw [add_smul,map_add]; abel
  map_smul' a b := by
    change (a*b 0) • y+f (a • Fin.tail b)=_
    rw [map_smul,smul_add,smul_smul]; rfl

theorem augment_cons {k n} (f : Word k →ₗ[F] Word n) (y : Word n) (j : Fin n) :
    mask (augment f y) j=Fin.cons (y j) (mask f j) := by
  apply dot_ext; intro z
  rw [←eval_mask]
  conv_rhs => rw [←tail_eta z,Quotient.dot_cons]
  change z 0*y j+f (Fin.tail z) j=_
  rw [eval_mask]

private theorem range_augment {k n} (f : Word k →ₗ[F] Word n) (inj : Function.Injective f)
    {y : Word n} (out : y∉f.range) : Function.Injective (augment f y) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change x 0 • y+f (Fin.tail x)=0 at hx
  have h : x 0=0 := by
    rcases (by decide : ∀ t:F, t=0 ∨ t=1) (x 0) with h|h
    · exact h
    rw [h,one_smul] at hx
    exact (out ⟨_,((CodeArithmetic.add_eq_zero_iff_eq _ _).mp hx).symm⟩).elim
  rw [h,zero_smul,zero_add] at hx
  have t := inj (hx.trans f.map_zero.symm)
  rw [←tail_eta x,h,t]; ext j; exact Fin.cases rfl (fun _ => rfl) j

namespace Frame
theorem unit_fibers {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 3)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (e : Word 4 ≃ₗ[F] fr.kernelCode) (y : C) (i : Fin 3)
    (sec : fr.eval y=(0,Pi.single i 1)) (ξ : Word 4) (hξ : ξ≠0) (b:F) :
    mult (augment (fr.encoder e) y.val) (Fin.cons b ξ)≤2 := by
  let f := fr.encoder e
  let E := augment f y.val
  have frange : f.range=fr.kernelCode := fr.encode_range e
  have fu : Function.Injective f :=
    C.subtype_injective.comp ((Submodule.inclusion_injective fr.kernel_le).comp e.injective)
  have yn : y.val∉f.range := by
    rintro ⟨x,hx⟩
    have eq : fr.embed (e x)=y := Subtype.ext hx
    have v := fr.eval_embed (e x)
    rw [eq,sec] at v
    have z : (Pi.single i (1:F) : Word 3)=0 := congrArg Prod.snd v
    have bad := congrFun z i; simp at bad
  have inj : Function.Injective E := range_augment f fu yn
  have dist : HasMinDistanceAtLeast E.range 28 := by
    rintro _ ⟨x,rfl⟩
    apply hd
    exact C.add_mem (C.smul_mem _ y.property) (fr.kernel_le (e (Fin.tail x)).property)
  have cap := mult_bound E inj dist (Fin.cons b ξ) (fun h => hξ (congrArg Fin.tail h))
  change mult E (Fin.cons b ξ)+g 4 28≤effective E.range at cap
  have len : effective E.range≤55 := by
    let s := fr.sites.filter (fun j => y.val j=0)
    have size := fr.card_sites (projective hk hd).1 (projective hk hd).2
    have hsum := fr.signed_sites (projective hk hd).1 (projective hk hd).2 y _ sec
    have wt : hammingNorm (Pi.single i (1:F) : Word 3)=1 := by exact (by decide : ∀ j:Fin 3, hammingNorm (Pi.single j (1:F) : Word 3)=1) i
    rw [wt] at hsum
    have card : (s.card:ℤ)=5 := by
      have pp (j : Fin 60) : 2*(if y.val j=0 then 1 else 0 : ℤ)=sign (y.val j)+1 := by
        unfold sign; split <;> decide
      have h := Finset.sum_congr (s₁:=fr.sites) rfl (fun j _ => pp j)
      rw [←Finset.mul_sum,Finset.sum_add_distrib,hsum] at h
      simp only [Finset.sum_const,size,nsmul_eq_mul,mul_one] at h
      dsimp [s]; rw [Finset.card_filter,Nat.cast_sum]
      simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]; omega
    have away := effective_away (C:=E.range) s (by
      rintro ⟨_,x,rfl⟩ j hj
      obtain ⟨site,j0⟩ := Finset.mem_filter.mp hj
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp site
      have w := eval_mask f (fr.site u) (Fin.tail x)
      rw [show mask f (fr.site u)=0 from fr.zero_on_site e u] at w
      change x 0*y.val (fr.site u)+f (Fin.tail x) (fr.site u)=0
      simp [j0,w,dot])
    omega
  change mult E (Fin.cons b ξ)≤2
  norm_num [g] at cap; omega
end Frame
end Binary60
