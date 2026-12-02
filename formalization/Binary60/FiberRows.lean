import Binary60.Normalize
import Binary60.ThreeBits
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

noncomputable def rowHist {k r n} (f : Word k →ₗ[F] Word n) (Y : Word r →ₗ[F] Word n)
    (ξ : Word k) (a : Word r) : ℤ :=
  ((Finset.univ.filter (fun j => mask f j=ξ ∧ mask Y j=a)).card:ℤ)

theorem hist_sum {k r n} (f : Word k →ₗ[F] Word n) (Y : Word r →ₗ[F] Word n)
    (ξ : Word k) (g : Word r → ℤ) :
    (∑ a,rowHist f Y ξ a*g a)=∑ j, if mask f j=ξ then g (mask Y j) else 0 := by
  simp only [rowHist,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul,
    ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  by_cases h : mask f j=ξ <;> simp [h]

theorem hist_mass {k r n} (f : Word k →ₗ[F] Word n) (Y : Word r →ₗ[F] Word n) (ξ : Word k) :
    (∑ a,rowHist f Y ξ a)=(mult f ξ:ℤ) := by
  simpa only [mul_one,mult,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    hist_sum f Y ξ (fun _ => 1)

theorem hist_walsh {k r n} (f : Word k →ₗ[F] Word n) (Y : Word r →ₗ[F] Word n) (ξ : Word k) (z : Word r) :
    walsh (rowHist f Y ξ) z=fiberSum f (Y z) ξ := by
  rw [walsh,hist_sum]; simp only [fiberSum,eval_mask]

noncomputable def deltaZero {k} (x : Word k) : ℤ := if x=0 then 1 else 0

theorem walsh_delta {k} (a : Word k) : walsh deltaZero a=1 := by simp [walsh,deltaZero,ite_mul,dot,sign]

noncomputable def translateSection {k r n} {C : BinaryCode n} {p : Fin n} (fr : Frame C p r)
    (e : Word k ≃ₗ[F] fr.kernelCode) (Y : Word r →ₗ[F] C) (off : Fin r → Word k) :
    Word r →ₗ[F] C where
  toFun z := Y z+fr.embed (e (∑ i,z i • off i))
  map_add' x y := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]; abel
  map_smul' a x := by simp [Pi.smul_apply,←smul_smul,←Finset.smul_sum,smul_add]

theorem translate_sec {k r n} {C : BinaryCode n} {p : Fin n} (fr : Frame C p r)
    (e : Word k ≃ₗ[F] fr.kernelCode) (Y : Word r →ₗ[F] C) (off : Fin r → Word k)
    (sec : ∀ z,fr.eval (Y z)=(0,z)) (z : Word r) :
    fr.eval (translateSection fr e Y off z)=(0,z) := by
  simp only [translateSection,LinearMap.coe_mk,AddHom.coe_mk,map_add,fr.eval_embed,add_zero,sec]

theorem translate_unit {k r n} {C : BinaryCode n} {p : Fin n} (fr : Frame C p r)
    (e : Word k ≃ₗ[F] fr.kernelCode) (Y : Word r →ₗ[F] C) (off : Fin r → Word k) (i : Fin r) (x:Word k) :
    fr.slice e (translateSection fr e Y off) (Pi.single i 1) x =
      fr.slice e Y (Pi.single i 1) (x+off i) := by
  have su : (∑ j,((Pi.single i (1:F) : Word r) j) • off j)=off i := by simp [Pi.single_apply,ite_smul]
  rw [fr.slice_eq,fr.slice_eq,map_add,map_add]
  change excess ((Y (Pi.single i 1)+fr.embed (e (∑ j,(Pi.single i (1:F) : Word r) j • off j)))+
    fr.embed (e x)).val=_
  rw [su]; congr 2; abel

namespace Frame
theorem walsh_slice {n k r} {C : BinaryCode n} {p : Fin n} (fr : Frame C p r)
    (four : ∀ x:C, 4∣hammingNorm x.val) (e : Word k ≃ₗ[F] fr.kernelCode)
    (Y : Word r →ₗ[F] C) (z : Word r) (ξ : Word k) (hn : ξ≠0) :
    8*walsh (fr.slice e Y z) ξ= -(2^k)*walsh (rowHist (fr.encoder e) (C.subtype.comp Y) ξ) z := by
  have t := slice_transform (fr.encoder e) (Y z).val (fun x => four (Y z+fr.embed (e x))) ξ
  rw [if_neg hn,zero_sub] at t
  rw [hist_walsh,neg_mul]; exact t

theorem normalize_three {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 3)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4∣hammingNorm x.val)
    (e : Word 4 ≃ₗ[F] fr.kernelCode) (multi : ∀ a:Word 3, mult (fr.encoder e) (Fin.cons 1 a)=4) :
    ∃ Y : Word 3 →ₗ[F] C, (∀ z,fr.eval (Y z)=(0,z)) ∧ ∀ (i : Fin 3) (x : Word 4),
      fr.slice e Y (Pi.single i 1) x=if Fin.tail x=0 then 1 else 0 := by
  obtain ⟨Y,sec⟩ := fr.section_exists (fr.independent hk hd (by decide)).1
  have par := fr.kernel_param hk hd (Or.inr rfl)
  have all : 2*3+1+effective fr.kernelCode=60 := by omega
  have off (i : Fin 3) : ∃ u:Word 3, ∀ x,fr.slice e Y (Pi.single i 1) x=if Fin.tail x=u then 1 else 0 := by
    let z : Word 3 := Pi.single i 1
    have nz : z≠0 := fun h => (by decide : (1:F)≠0) (by simpa [z] using congrFun h i)
    apply paired_unit _
    · intro x; exact (fr.slice_bounds hk hd four e Y sec z nz x).1
    · have s := fr.slice_sum (projective hk hd).1 (projective hk hd).2 four e Y sec z all
      have w : hammingNorm z=1 := (by decide : ∀ i : Fin 3,hammingNorm (Pi.single i (1:F):Word 3)=1) i
      rw [w] at s; change (∑ x,fr.slice e Y z x)=2; omega
    · intro a
      let ξ : Word 4 := Fin.cons 1 a
      have nξ : ξ≠0 := cons_ne (Or.inl (by decide))
      obtain ⟨m,s⟩ := bit_fibers (fr.encoder e) (Y z).val ξ
      have b := fr.unit_fibers hk hd e (Y z) i (sec z) ξ nξ
      have d := b 0; have g := b 1
      have h := slice_transform (fr.encoder e) (Y z).val (fun x => four (Y z+fr.embed (e x))) ξ
      rw [if_neg nξ] at h
      have m4 : mult (fr.encoder e) ξ=4 := multi a
      change walsh (sliceT (fr.encoder e) (Y z).val) ξ=0
      dsimp only at m s; omega
  choose u hu using off
  let shift : Fin 3 → Word 4 := fun i => Fin.cons (0:F) (u i)
  refine ⟨translateSection fr e Y shift,translate_sec fr e Y shift sec,?_⟩
  intro i x; rw [translate_unit,hu]
  change (if Fin.tail x+u i=u i then _ else _) = _
  simp only [add_eq_right]
end Frame
end Binary60
