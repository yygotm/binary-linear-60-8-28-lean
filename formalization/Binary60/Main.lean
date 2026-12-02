import Binary60.LastBasis
import Binary60.LastArrays
import Binary60.FourLines

namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Frame
theorem no_length50 {C : BinaryCode 60} {p : Fin 60} (fr : Frame C p 4)
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C,4∣hammingNorm x.val)
    (l : effective fr.kernelCode=50) (one44 : A C 4≤1) : False := by
  obtain ⟨e,_,inside,outside⟩ := fr.six_eight_basis hk hd four l
  obtain ⟨Y,sec⟩ := fr.section_exists (fr.independent hk hd (by decide)).1
  let T := fr.slice e Y
  let H := rowHist (fr.encoder e) (C.subtype.comp Y)
  apply Last.six_eight_rows T H (hist_nonneg _ _)
  · intro a na; dsimp only [H]; rw [hist_mass,inside a na]; rfl
  · intro a; dsimp only [H]; rw [hist_mass,outside]; rfl
  · exact fr.last_link four e Y
  · exact fr.slice_bounds hk hd four e Y sec
  · intro z hz x
    have nz : z≠0 := by rintro rfl; simp at hz
    obtain ⟨i,hi⟩ := (by decide : ∀ z:Word 4,hammingNorm z=3 → ∃ i,z i=0) z hz
    exact fr.pair_slice_bounds hk hd four e Y sec z nz i hi x
  · let codeword := fun x => Y Last.ones+fr.embed (e x)
    let S := Finset.univ.filter (fun w:C => hammingNorm w.val=44)
    have cap : S.card≤1 := by change (wordCount C 44)≤1; exact_mod_cast one44
    have inS (x) (h:T Last.ones x=4) : codeword x∈S := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      have d := four (codeword x)
      change ((hammingNorm (codeword x).val:ℤ)-28)/4=4 at h
      omega
    intro x y hx hy
    have eq := Finset.card_le_one.mp cap _ (inS x hx) _ (inS y hy)
    have v := add_left_cancel (show Y Last.ones+fr.embed (e x)=Y Last.ones+fr.embed (e y) from eq)
    exact e.injective (Submodule.inclusion_injective fr.kernel_le v)
  · intro z nz; simpa [T,l] using (fr.last_sums hk hd four e Y sec).2 z nz
end Frame

/-- No binary linear code on all 60 positions has dimension eight and
minimum distance at least 28, conditional on the two named classical inputs. -/
theorem noCode60_weak (d14 : D14) (w8 : W8) : NoCode 60 8 28 := by
  rintro ⟨C,hk,hd⟩
  obtain ⟨E,er,d,even⟩ := make_even (d:=14) C 0 hd (by decide)
  have r : rank E=8 := er.trans hk
  have four := four_divisible d14 r d even
  obtain ⟨count,p,⟨fr⟩⟩ := Frame.four_lines_weak w8 r d four
  obtain ⟨surj,dim⟩ := fr.independent r d (by decide)
  let e : Word 3 ≃ₗ[F] fr.kernelCode := (Module.finBasisOfFinrankEq F fr.kernelCode dim).equivFun.symm
  obtain ⟨Y,sec⟩ := fr.section_exists surj
  rcases (fr.last_sums r d four e Y sec).1 with h|h
  · exact fr.no_length49 r d four h
  · exact fr.no_length50 r d four h (by omega)

theorem noCode60 (d14 : D14) (kt : KT) : NoCode 60 8 28 :=
  noCode60_weak d14 (W8_of_KT kt)
end Binary60
