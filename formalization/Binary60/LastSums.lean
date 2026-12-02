import Binary60.ExtraSites
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
theorem hist_nonneg {k r n} (f : Word k →ₗ[F] Word n) (Y : Word r →ₗ[F] Word n) (a : Word k) (x : Word r) :
    0≤rowHist f Y a x := Int.natCast_nonneg _
namespace Frame
variable {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 4)
theorem last_sums (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C,4∣hammingNorm x.val) (e : Word 3 ≃ₗ[F] fr.kernelCode)
    (Y : Word 4 →ₗ[F] C) (sec : ∀ z,fr.eval (Y z)=(0,z)) :
    let L := effective fr.kernelCode
    (L=49 ∨ L=50) ∧ ∀ z, z≠0 →
    (∑ x,fr.slice e Y z x)=(if L=49 then (if hammingNorm z≤2 then 1 else 9) else
      if hammingNorm z=1 then 0 else if hammingNorm z=2 then 2 else if hammingNorm z=3 then 8 else 10) := by
  obtain ⟨eta,sum,h⟩ := fr.extra_sites hk hd four e Y sec
  dsimp only
  refine ⟨by omega,?_⟩
  intro z nz; rw [h z]
  have num : ∀ w:Word 4,w≠0 → ∀ j:Fin 2,
      -5+4*(hammingNorm w:ℤ)-((j.val:ℤ)+1)*sign (∑ i,w i)=
      (if j=1 then (if hammingNorm w≤2 then 1 else 9) else if hammingNorm w=1 then 0 else
        if hammingNorm w=2 then 2 else if hammingNorm w=3 then 8 else 10) := by decide
  rcases eta with h|h
  · have l : effective fr.kernelCode≠49 := by omega
    rw [h,if_neg l]; exact num z nz 0
  · have l : effective fr.kernelCode=49 := by omega
    rw [h,if_pos l]; exact num z nz 1

theorem last_link (four : ∀ x:C,4∣hammingNorm x.val) (e : Word 3 ≃ₗ[F] fr.kernelCode)
    (Y : Word 4 →ₗ[F] C) (z : Word 4) (a : Word 3) (na : a≠0) :
    walsh (fr.slice e Y z) a= -walsh (rowHist (fr.encoder e) (C.subtype.comp Y) a) z := by
  have h := fr.walsh_slice four e Y z a na; omega
end Frame
end Binary60
