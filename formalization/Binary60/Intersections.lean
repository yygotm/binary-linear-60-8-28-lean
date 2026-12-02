import Binary60.Pencils
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem cut_equal {n : ℕ} (C : BinaryCode n) (W : Submodule F (Module.Dual F C)) (i j : Fin n) :
    column (cut C W) i=column (cut C W) j ↔ lincol C i+lincol C j∈W := by
  have binary : ∀ s t:F, s+t=0 ↔ s=t := by decide
  conv_rhs => rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W)]
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h y hy
    exact (binary _ _).mpr (DFunLike.congr_fun h (⟨y.val,y,hy,rfl⟩ : cut C W))
  · intro h; ext ⟨_,y,hy,rfl⟩
    exact (binary _ _).mp (h y hy)

theorem cut_active {n : ℕ} (C : BinaryCode n) (W : Submodule F (Module.Dual F C)) (i : Fin n) :
    i∈active (cut C W) ↔ lincol C i∉W := by
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,←cut_zero,not_forall]

private theorem binary_add_cancel {V : Type*} [AddCommGroup V] [Module F V] (x y : V) :
    x+(x+y)=y := by
  have h : x+x=(1+1:F) • x := by rw [add_smul,one_smul]
  rw [←add_assoc,h,show (1+1:F)=0 by decide,zero_smul,zero_add]

private theorem binary_sum_zero {V : Type*} [AddCommGroup V] [Module F V] (x y : V) :
    x+y=0 ↔ x=y := by
  constructor
  · intro h; calc x=x+(x+y) := by rw [h,add_zero]
                  _=y := binary_add_cancel _ _
  · rintro rfl
    calc x+x=(1+1:F) • x := by rw [add_smul,one_smul]
         _=0 := by rw [show (1+1:F)=0 by decide,zero_smul]

private theorem deg_pairs {n : ℕ} (C : BinaryCode n) (p : Fin n) :
    valency C p=∑ u,∑ v, if u<v ∧ lincol C u+lincol C v=lincol C p then (1:ℤ) else 0 := by
  simp only [valency,pencil,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Fintype.sum_prod_type]

theorem intersection_number {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    {i j k : Fin 60} (h : IsLine C i j k) :
    let R := cut C (plane C i j)
    valency C i+valency C j+valency C k=3+dup R (active R) := by
  let W := plane C i j
  let R := cut C W
  let L := lincol C
  let s : Finset (Fin 60) := {i,j,k}
  obtain ⟨ij,jk,eq⟩ := h
  have sumcol : L i+L j=L k := (line_equation C i j k).mp eq
  obtain ⟨fu,pr⟩ := projective hk hd
  have linj : Function.Injective L := by intro a b he; apply pr; ext x; exact DFunLike.congr_fun he x
  have ln (u : Fin 60) : L u≠0 := by intro he; apply fu u; ext x; exact DFunLike.congr_fun he x
  have allowed (p : Module.Dual F C) : p∈W ↔ p=0 ∨ p=L i ∨ p=L j ∨ p=L k := by
    change p∈(lineMap (L i) (L j)).range ↔ _
    rw [mem_lineMap,sumcol]
  have sites (u) : L u∈W ↔ u∈s := by simp [allowed,ln,linj.eq_iff,s]
  have activeR : active R=Finset.univ.filter (fun u => u∉s) := by
    ext u; simp only [R,cut_active,Finset.mem_filter,Finset.mem_univ,true_and]
    exact not_congr (sites u)
  have dupR : dup R (active R)=∑ u,∑ v, if u∉s ∧ v∉s ∧ u<v ∧ L u+L v∈W then (1:ℤ) else 0 := by
    simp only [dup,dupSet,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
      Finset.sum_product,activeR,Finset.sum_filter,R,cut_equal]
    apply Finset.sum_congr rfl; intro u _
    by_cases uh : u∈s
    · simp [uh]
    · simp only [uh,not_false_eq_true,true_and,if_true,if_false]
      apply Finset.sum_congr rfl; intro v _
      by_cases vh : v∈s <;> simp [uh,vh,L]
  have special : (∑ u,∑ v,if u∈s ∧ v∈s ∧ u<v then (1:ℤ) else 0)=3 := by
    have cp : (∑ u ∈ s,∑ v ∈ s,if u<v then (1:ℤ) else 0)=3 := by
      have ni : i ∉ ({j,k}:Finset (Fin 60)) := by simp [ne_of_lt ij,ne_of_lt (ij.trans jk)]
      have nj : j ∉ ({k}:Finset (Fin 60)) := by simp [ne_of_lt jk]
      simp only [s,Finset.sum_insert ni,Finset.sum_insert nj,Finset.sum_singleton]
      simp [ij,jk,ij.trans jk,not_lt.mpr ij.le,not_lt.mpr jk.le,not_lt.mpr (ij.trans jk).le]
    rw [←cp]
    have eqs : s=Finset.univ.filter (fun u => u∈s) := by ext; simp
    conv_rhs => rw [eqs]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro u _
    by_cases hu : u∈s
    · simp only [hu,true_and,if_true]
      apply Finset.sum_congr rfl; intro v _
      by_cases hv : v∈s <;> simp [hv]
    · simp [hu]
  change valency C i+valency C j+valency C k=3+dup R (active R)
  rw [deg_pairs,deg_pairs,deg_pairs,dupR,←special]
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  change (if u<v ∧ L u+L v=L i then _ else _)+(if u<v ∧ L u+L v=L j then _ else _)+
      (if u<v ∧ L u+L v=L k then _ else _) = _
  by_cases uv : u<v
  · have nz : L u+L v≠0 := fun e => (ne_of_lt uv) (linj ((binary_sum_zero _ _).mp e))
    have n₁ : L i≠L j := fun e => (ne_of_lt ij) (linj e)
    have n₂ : L j≠L k := fun e => (ne_of_lt jk) (linj e)
    have n₃ : L i≠L k := fun e => (ne_of_lt (ij.trans jk)) (linj e)
    have back (a b) (ha : a∈s) (hs : L a+L b∈W) : b∈s := (sites b).mp <|
      (binary_add_cancel (L a) (L b)) ▸ W.add_mem ((sites a).mpr ha) hs
    by_cases ha : u∈s <;> by_cases hb : v∈s
    · have hh := W.add_mem ((sites u).mpr ha) ((sites v).mpr hb)
      rcases (allowed _).mp hh with d|d|d|d <;> first | contradiction |
        (rw [d]; simp [ha,hb,uv,n₁,n₂,n₃,Ne.symm n₁,Ne.symm n₂,Ne.symm n₃])
    · have off : L u+L v∉W := fun he => hb (back _ _ ha he)
      have hh := mt (allowed _).mpr off
      push_neg at hh; simp [ha,hb,uv,hh]
    · have off : L u+L v∉W := fun he => ha (back _ _ hb (add_comm (L u) (L v) ▸ he))
      have hh := mt (allowed _).mpr off
      push_neg at hh; simp [ha,hb,uv,hh]
    · rw [allowed]
      simp only [uv,true_and,ha,hb,not_false_eq_true,false_and,ite_false,zero_add,nz,false_or]
      by_cases e : L u+L v=L i
      · rw [e]; simp [n₁,n₃]
      by_cases f : L u+L v=L j
      · rw [f]; simp [Ne.symm n₁,n₂]
      simp [e,f]
  · simp [uv,and_assoc]
end Binary60
