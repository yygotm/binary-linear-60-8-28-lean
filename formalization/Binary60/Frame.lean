import Binary60.Pencils
import Binary60.Simplex
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

/-- A choice of r distinct lines at the center p, with each pair in increasing order. -/
structure Frame {n : ℕ} (C : BinaryCode n) (p : Fin n) (r : ℕ) where
  pair : Fin r ↪ Fin n × Fin n
  member : ∀ q, pair q∈pencil C p

theorem frame_of_degree {n r : ℕ} {C : BinaryCode n} {p : Fin n} (h : r≤(pencil C p).card) :
    Nonempty (Frame C p r) := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin r ↪ ↥(pencil C p)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨e.trans (Function.Embedding.subtype _),fun q => (e q).property⟩⟩

namespace Frame
variable {n r : ℕ} {C : BinaryCode n} {p : Fin n} (fr : Frame C p r)

def side (q : Fin r) (b : Bool) : Fin n := if b then (fr.pair q).2 else (fr.pair q).1

def site : Option (Fin r × Bool) → Fin n
  | none => p
  | some (q,b) => fr.side q b

theorem relation (q : Fin r) (b : Bool) :
    lincol C (fr.side q b)+lincol C (fr.side q (!b))=lincol C p := by
  have h := (Finset.mem_filter.mp (fr.member q)).2.2
  cases b <;> first | exact h | exact (add_comm _ _).trans h

theorem site_injective (hf : full C) (pr : Function.Injective (column C)) : Function.Injective fr.site := by
  let L := lincol C
  have inj : Function.Injective L := by intro a b he; apply pr; ext x; exact DFunLike.congr_fun he x
  have nz (u) : L u≠0 := by intro he; apply hf u; ext x; exact DFunLike.congr_fun he x
  have ne (q b) : fr.side q b≠p := by
    intro e
    have h := fr.relation q b
    rw [e] at h
    exact nz _ (add_eq_left.mp h)
  have endpoint {q a : Fin r} {b d : Bool} (h : fr.side q b=fr.side a d) : q=a ∧ b=d := by
    have rel := (fr.relation q b).trans (fr.relation a d).symm
    rw [h] at rel
    have other := inj (add_left_cancel rel)
    have lt₁ := (Finset.mem_filter.mp (fr.member q)).2.1
    have lt₂ := (Finset.mem_filter.mp (fr.member a)).2.1
    cases b <;> cases d <;> simp only [side,Bool.not_false,Bool.not_true,if_true,if_false,
      Bool.false_eq_true,ite_false] at h other
    · exact ⟨fr.pair.injective (Prod.ext h other),rfl⟩
    · omega
    · omega
    · exact ⟨fr.pair.injective (Prod.ext other h),rfl⟩
  intro x y he
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => exact (ne y.1 y.2 he.symm).elim
  | some x =>
    cases y with
    | none => exact (ne x.1 x.2 he).elim
    | some y =>
      obtain ⟨h,b⟩ := endpoint (show fr.side x.1 x.2=fr.side y.1 y.2 from he)
      exact congrArg some (Prod.ext h b)

noncomputable def sites := Finset.univ.image fr.site

theorem card_sites (hf : full C) (pr : Function.Injective (column C)) :
    fr.sites.card=2*r+1 := by
  simp [sites,Finset.card_image_of_injective _ (fr.site_injective hf pr),mul_comm]

def eval : C →ₗ[F] (F × Word r) where
  toFun x := (x.val p,fun i => x.val (fr.side i false))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def kernelCode := fr.eval.ker.map C.subtype

theorem rank_kernel : rank fr.kernelCode=Module.finrank F fr.eval.ker :=
  (Submodule.equivMapOfInjective C.subtype C.subtype_injective fr.eval.ker).finrank_eq.symm

theorem kernel_distance {d : ℕ} (hd : HasMinDistanceAtLeast C d) :
    HasMinDistanceAtLeast fr.kernelCode d := by rintro _ ⟨x,h,rfl⟩; exact hd _ x.property

theorem kernel_four (four : ∀ x:C, 4 ∣ hammingNorm x.val) :
    ∀ x:fr.kernelCode, 4 ∣ hammingNorm x.val := by rintro ⟨_,x,h,rfl⟩; exact four x

theorem kernel_length (hf : full C) (pr : Function.Injective (column C)) :
    effective fr.kernelCode + (2*r+1) ≤ n := by
  rw [←fr.card_sites hf pr]
  apply effective_away
  rintro ⟨_,x,h,rfl⟩ j hj
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hj
  have eq : fr.eval x=0 := h
  have hp : x.val p=0 := congrArg Prod.fst eq
  have all (i) : x.val (fr.side i false)=0 := congrArg (fun v:F × Word r => v.2 i) eq
  cases s with
  | none => exact hp
  | some s =>
    obtain ⟨i,b⟩ := s
    cases b
    · exact all i
    · have step := DFunLike.congr_fun (fr.relation i false) x
      change x.val (fr.side i false)+x.val (fr.side i true)=x.val p at step
      change x.val (fr.side i true)=0
      simpa only [all,zero_add,hp] using step

theorem independent {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p r)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (hr : 1≤r ∧ r≤4) :
    Function.Surjective fr.eval ∧ rank fr.kernelCode=7-r := by
  obtain ⟨hf,pr⟩ := projective hk hd
  have len := fr.kernel_length hf pr
  have ker := fr.rank_kernel
  have add := fr.eval.finrank_range_add_finrank_ker
  change Module.finrank F C=8 at hk
  rw [hk,←ker] at add
  have dim : Module.finrank F (F × Word r)=r+1 := by simp [Module.finrank_prod,Word,add_comm]
  have le := Submodule.finrank_le fr.eval.range
  rw [dim] at le
  have g0 := griesmer fr.kernelCode 28 (fr.kernel_distance hd)
  change g (rank fr.kernelCode) 28≤_ at g0
  have b : Module.finrank F fr.eval.range=r+1 := by
    by_contra! h
    have hker : 8-r≤rank fr.kernelCode := by omega
    have lower := (g_mono_rank 28 hker).trans g0
    obtain h1|h2|h3|h4 : r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    · subst r
      have eq7 : rank fr.kernelCode=7 := by
        by_contra e
        have hi := (g_mono_rank 28 (show 8≤rank fr.kernelCode by omega)).trans g0
        norm_num [g] at hi; omega
      have high := compressed_lower eq7 (fr.kernel_distance hd)
      omega
    all_goals subst r <;> norm_num [g] at lower len <;> omega
  exact ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (dim ▸ b)),by omega⟩

theorem kernel_param {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p r)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (hr : r=2 ∨ r=3) :
    (r=2 ∧ rank fr.kernelCode=5 ∧ effective fr.kernelCode=55) ∨
    (r=3 ∧ rank fr.kernelCode=4 ∧ effective fr.kernelCode=53) := by
  obtain ⟨hf,pr⟩ := projective hk hd
  have rank := (fr.independent hk hd (by omega)).2
  have len := fr.kernel_length hf pr
  have gr := griesmer fr.kernelCode 28 (fr.kernel_distance hd)
  change g (Binary58.rank fr.kernelCode) 28≤_ at gr
  rw [rank] at gr
  rcases hr with rfl|rfl <;> norm_num [g] at gr <;> omega
end Frame
end Binary60
