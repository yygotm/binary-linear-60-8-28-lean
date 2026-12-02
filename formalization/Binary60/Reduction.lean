import Binary58.Main
import Binary60.Inputs
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private def padOne {n : ℕ} : Word n →ₗ[F] Word (n+1) where
  toFun x := Fin.cons 0 x
  map_add' _ _ := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' _ _ := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem pad_exists {n k d : ℕ}
    (ex : ∃ C : BinaryCode n, rank C=k ∧ HasMinDistanceAtLeast C d) :
    ∃ C : BinaryCode (n+1), rank C=k ∧ HasMinDistanceAtLeast C d := by
  obtain ⟨C,hk,hd⟩ := ex
  let f := (padOne (n:=n)).comp C.subtype
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext (fun j => congrFun he j.succ))
  refine ⟨f.range,(LinearMap.finrank_range_of_inj hi).trans hk,?_⟩
  rintro _ ⟨x,rfl⟩ hn
  have lo := hd _ x.property (fun h => hn ((show x=0 from Subtype.ext h) ▸ map_zero f))
  change d ≤ hammingNorm (padOne x.val)
  rw [norm_eq_sum,Fin.sum_univ_succ]
  change d ≤ (0: F).val + ∑ j, (x.val j).val
  simpa only [ZMod.val_zero,zero_add,← norm_eq_sum] using lo


theorem pad_to {n k d N : ℕ} (C : BinaryCode n) (hk : rank C=k) (hd : HasMinDistanceAtLeast C d) (hle : n ≤ N) :
    ∃ X : BinaryCode N, rank X=k ∧ HasMinDistanceAtLeast X d := by
  induction N, hle using Nat.le_induction with
  | base => exact ⟨C,hk,hd⟩
  | succ i hi ih => exact pad_exists ih

theorem compressed_lower {n : ℕ} {C : BinaryCode n} (hk : rank C=7)
    (hd : HasMinDistanceAtLeast C 28) : 59 ≤ effective C :=
  length_lower_bound (compressMap C).range
    ((LinearMap.finrank_range_of_inj (compress_injective C)).trans hk) (compress_distance hd)

private theorem two_sites {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    {i j : Fin 60} (hne : i≠j) (hn : column C i ≠ 0)
    (hz : ∀ x : C, x.val i=0 → x.val j=0) : False := by
  let f := lincol C i
  have hf : f≠0 := by intro he; apply hn; ext x; exact DFunLike.congr_fun he x
  let K := f.ker.map C.subtype
  have hr : rank K = Module.finrank F f.ker :=
    (Submodule.equivMapOfInjective C.subtype C.subtype_injective f.ker).finrank_eq.symm
  have r := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  change Module.finrank F C=8 at hk
  have kd : HasMinDistanceAtLeast K 28 := by
    rintro _ ⟨x,hx,rfl⟩; exact hd _ x.property
  have bound := compressed_lower (C:=K) (by omega) kd
  have off := effective_away (C:=K) {i,j} (by
    rintro ⟨_,x,hx,rfl⟩ p hp
    have hi : x.val i=0 := hx
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hi
    · obtain rfl := Finset.mem_singleton.mp h
      exact hz x hi)
  simp only [Finset.card_insert_of_notMem (show i∉({j} : Finset (Fin 60)) by simpa using hne),Finset.card_singleton] at off
  omega

theorem projective {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) :
    full C ∧ Function.Injective (column C) := by
  have someSite : ∃ i, column C i ≠ 0 := by
    by_contra! h
    have z := effective_away (C:=C) Finset.univ (fun x i _ => DFunLike.congr_fun (h i) x)
    have g0 := griesmer C 28 hd
    change g (rank C) 28 ≤ _ at g0
    rw [hk] at g0
    norm_num [g] at z g0
    omega
  obtain ⟨i,hi⟩ := someSite
  have hf : full C := by
    intro j hj
    exact two_sites hk hd (by rintro rfl; exact hi hj) hi (fun x _ => DFunLike.congr_fun hj x)
  refine ⟨hf,?_⟩
  intro i j he
  by_contra h
  exact two_sites hk hd h (hf i) (fun x hx => (DFunLike.congr_fun he x).symm.trans hx)

theorem no_weight30 (d14 : D14) {C : BinaryCode 60} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 28) (x : C) : hammingNorm x.val ≠ 30 := by
  intro hw
  have hx : x≠0 := by intro h; simp [h] at hw
  let R := (puncture x.val C).range
  have r := residual_dimension hd x hx (by omega)
  change Module.finrank F R + 1 = Module.finrank F C at r
  have rr : rank R=7 := by change Module.finrank F C=8 at hk; dsimp [rank]; omega
  have hdist : HasMinDistanceAtLeast R 13 := by simpa only [hw] using residual_distance hd x
  have off := effective_residual x
  have hi := effective_le C
  change effective R + hammingNorm x.val ≤ _ at off
  obtain ⟨E,he,ed⟩ := pad_to (N:=30) (compressMap R).range
    ((LinearMap.finrank_range_of_inj (compress_injective R)).trans rr) (compress_distance hdist) (by omega)
  let f := (extendParity (n:=30)).comp E.subtype
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (funext fun j => congrFun h j.succ)
  apply d14
  refine ⟨f.range,(LinearMap.finrank_range_of_inj inj).trans he,?_⟩
  rintro _ ⟨a,rfl⟩ ha
  have lo := ed _ a.property (fun h => ha ((show a=0 from Subtype.ext h) ▸ map_zero f))
  change 14 ≤ hammingNorm (extendParity a.val)
  rw [extend_weight]; omega
end Binary60
