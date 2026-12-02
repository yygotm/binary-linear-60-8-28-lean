import Binary60.Chart
import Binary60.FourBits
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem fiber_bound {n k d : ℕ} {C : BinaryCode n} (hk : rank C=k+1)
    (hd : HasMinDistanceAtLeast C d) (f : C →ₗ[F] F) (hf : f≠0)
    (hfiber : (Finset.univ.filter fun i => lincol C i=f).Nonempty) :
    (Finset.univ.filter fun i => lincol C i=f).card + g k d ≤ effective C := by
  classical
  let t := Finset.univ.filter fun i => lincol C i=f
  let z := Finset.univ \ active C
  obtain ⟨i,hi⟩ := hfiber
  have hif := (Finset.mem_filter.mp hi).2
  have ht (j) (hj : j∈t) : j∈active C := by
    have hjf := (Finset.mem_filter.mp hj).2
    by_contra hn
    apply hf
    ext x
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,by
      change lincol C j x ≠ 0
      rwa [hjf]⟩)
  have dis : Disjoint z t := Finset.disjoint_left.mpr (fun j hz hj =>
    (Finset.mem_sdiff.mp hz).2 (ht j hj))
  have hh := shorten_bound hk hd {i} (z ∪ t) (by
    intro x j hj
    obtain ⟨hx,hs⟩ := mem_shorten.mp x.property
    rcases Finset.mem_union.mp hj with hz | htj
    · by_contra h
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x.val,hx⟩,h⟩)
    · have hjf := (Finset.mem_filter.mp htj).2
      have eq := DFunLike.congr_fun (hjf.trans hif.symm) (⟨x.val,hx⟩ : C)
      exact eq.trans (hs i (by simp)))
  rw [Finset.card_union_of_disjoint dis] at hh
  have hz : z.card = n-effective C := by simp [z,Finset.card_sdiff_of_subset (Finset.subset_univ _),active_card]
  change t.card + g k d ≤ _
  simp only [Finset.card_singleton,Nat.add_sub_cancel] at hh
  have := effective_le C
  omega


noncomputable def mult {k n} (f : Word k →ₗ[F] Word n) (ξ : Word k) : ℕ :=
  (Finset.univ.filter (fun j => mask f j=ξ)).card

theorem mult_zero_sign {k n} (f : Word k →ₗ[F] Word n) (ξ : Word k) :
    fiberSum f 0 ξ=(mult f ξ:ℤ) := by
  simp only [fiberSum,mult,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Pi.zero_apply,sign,ite_true]

private theorem active_iff {n} (C : BinaryCode n) (j : Fin n) : j∈active C ↔ ∃ x:C, x.val j≠0 := by
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mask_inactive {k n} (f : Word k →ₗ[F] Word n) (j : Fin n) :
    mask f j=0 ↔ j∉active f.range := by
  constructor
  · intro h ha; obtain ⟨u,hn⟩ := (active_iff _ _).mp ha
    obtain ⟨_,x,rfl⟩ := u
    have eq := eval_mask f j x
    apply hn; simpa [h,dot] using eq
  · intro h
    funext i; change f (Pi.single i 1) j=0
    by_contra ne
    exact h ((active_iff _ _).mpr ⟨⟨_,_,rfl⟩,ne⟩)

theorem mult_zero {k n} (f : Word k →ₗ[F] Word n) :
    mult f 0+effective f.range=n := by
  have eq : Finset.univ.filter (fun j => mask f j=0)=Finset.univ \ active f.range := by
    ext j; simp [mask_inactive]
  rw [mult,eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),active_card,Finset.card_univ,Fintype.card_fin]
  have := effective_le f.range; omega

namespace Frame
variable {n k r : ℕ} {C : BinaryCode n} {p : Fin n} (fr : Frame C p r)

noncomputable def encoder (e : Word k ≃ₗ[F] fr.kernelCode) : Word k →ₗ[F] Word n :=
  C.subtype.comp (fr.embed.comp e.toLinearMap)

theorem encode_range (e : Word k ≃ₗ[F] fr.kernelCode) : (fr.encoder e).range=fr.kernelCode := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩; exact (e x).property
  · intro h; exact ⟨e.symm ⟨y,h⟩,congrArg (fun x:fr.kernelCode => x.val) (e.apply_symm_apply _)⟩

theorem zero_on_site (e : Word k ≃ₗ[F] fr.kernelCode) (u : Option (Fin r × Bool)) :
    mask (fr.encoder e) (fr.site u)=0 := by
  apply (mask_inactive _ _).mpr
  rw [fr.encode_range]
  intro h
  obtain ⟨y,hn⟩ := (Finset.mem_filter.mp h).2
  have z := fr.eval_embed y
  have zp : y.val p=0 := congrArg Prod.fst z
  have za (i : Fin r) : y.val (fr.side i false)=0 := congrArg (fun a:F × Word r => a.2 i) z
  apply hn
  cases u with
  | none => exact zp
  | some u =>
    obtain ⟨i,b⟩ := u
    cases b
    · exact za i
    · have v := DFunLike.congr_fun (fr.relation i false) (fr.embed y)
      change y.val (fr.side i false)+y.val (fr.side i true)=y.val p at v
      change y.val (fr.side i true)=0; simpa only [za,zp,zero_add] using v

theorem signed_sites (hf : full C) (pr : Function.Injective (column C)) (y : C) (z : Word r)
    (he : fr.eval y=(0,z)) :
    (∑ j∈fr.sites,sign (y.val j))=1+2*((r:ℤ)-2*(hammingNorm z:ℤ)) := by
  have zp : y.val p=0 := congrArg Prod.fst he
  have za (i : Fin r) : y.val (fr.side i false)=z i := congrArg (fun a:F × Word r => a.2 i) he
  have zb (i : Fin r) : y.val (fr.side i true)=z i := by
    have v := DFunLike.congr_fun (fr.relation i false) y
    change y.val (fr.side i false)+y.val (fr.side i true)=y.val p at v
    rw [za,zp] at v
    exact (by decide : ∀ a b:F, a+b=0 → b=a) _ _ v
  have bit (i : Fin r) (b : Bool) : sign (y.val (fr.site (some (i,b))))=sign (z i) := by
    cases b <;> first | exact congrArg sign (za i) | exact congrArg sign (zb i)
  rw [sites,Finset.sum_image (fun _ _ _ _ h => fr.site_injective hf pr h)]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  have np : sign (y.val (fr.site none))=1 := by change sign (y.val p)=1; simp [zp,sign]
  simp only [np,bit,Fintype.sum_bool]
  have s := signed_univ z
  change (∑ i,sign (z i))=_ at s
  simp only [←two_mul,←Finset.mul_sum]; omega

theorem slice_sum {C : BinaryCode 60} {p : Fin 60} {r k} (fr : Frame C p r)
    (hf : full C) (pr : Function.Injective (column C))
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (e : Word k ≃ₗ[F] fr.kernelCode)
    (Y : Word r →ₗ[F] C) (sec : ∀ z,fr.eval (Y z)=(0,z)) (z : Word r)
    (allSites : 2*r+1+effective fr.kernelCode=60) :
    8*(∑ x,fr.slice e Y z x)=2^k*(3-2*(r:ℤ)+4*(hammingNorm z:ℤ)) := by
  let f := fr.encoder e
  have sub : fr.sites⊆Finset.univ.filter (fun j => mask f j=0) := by
    intro j h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fr.zero_on_site e i⟩
  have eq : fr.sites=Finset.univ.filter (fun j => mask f j=0) := by
    apply Finset.eq_of_subset_of_card_le sub
    change mult f 0≤_
    rw [fr.card_sites hf pr]
    have m := mult_zero f
    change mult f 0+effective (fr.encoder e).range=60 at m
    rw [fr.encode_range] at m; omega
  have s : fiberSum f (Y z).val 0=1+2*((r:ℤ)-2*(hammingNorm z:ℤ)) := by
    rw [←fr.signed_sites hf pr (Y z) z (sec z),eq,Finset.sum_filter]; rfl
  have t := slice_transform f (Y z).val (fun x => four (Y z+fr.embed (e x))) 0
  rw [if_pos rfl,s,FourBits.walsh_zero] at t
  change 8*(∑ x,sliceT f (Y z).val x)=_
  linear_combination t
end Frame
end Binary60
