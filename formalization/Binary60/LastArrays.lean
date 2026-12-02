import Binary60.SixRows
namespace Binary60.Last
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
theorem six_eight_rows (T : Word 4 → Word 3 → ℤ) (H : Word 3 → Word 4 → ℤ)
    (nn : ∀ a x,0≤H a x)
    (inside : ∀ a:Word 2,a≠0 → (∑ u,H (Fin.cons 0 a) u)=6)
    (outside : ∀ a:Word 2,(∑ u,H (Fin.cons 1 a) u)=8)
    (link : ∀ z a,a≠0 → walsh (T z) a= -walsh (H a) z)
    (bound : ∀ z,z≠0 → ∀ x,0≤T z x ∧ T z x≤4)
    (low : ∀ z,hammingNorm z=3 → ∀ x,T z x≤2)
    (unique4 : ∀ x y,T ones x=4 → T ones y=4 → x=y)
    (tot : ∀ z,z≠0 → (∑ x,T z x)=
      (if hammingNorm z=1 then 0 else if hammingNorm z=2 then 2 else if hammingNorm z=3 then 8 else 10)) : False := by
  have wz : ∀ z:Word 4,z≠0 → 1≤hammingNorm z := by decide
  have no (z:Word 4) (h:0<hammingNorm z) : z≠0 := by rintro rfl; simp at h
  have un (a:Word 3) (na:a≠0) (z:Word 4) (w:hammingNorm z=1) : walsh (H a) z=0 := by
    have nz := no z (by omega)
    have s : (∑ x,T z x)=0 := by simpa [w] using tot z nz
    have v := FourBits.magnitude (fun x => (bound z nz x).1) a
    rw [s] at v
    have l := link z a na; omega
  have pair (a:Word 3) (na:a≠0) (z:Word 4) (w:hammingNorm z=2) :
      -2≤walsh (H a) z ∧ walsh (H a) z≤2 ∧ 4∣walsh (H a) z+∑ u,H a u := by
    have nz := no z (by omega)
    have s : (∑ x,T z x)=2 := by simpa [w] using tot z nz
    have v := FourBits.magnitude (fun x => (bound z nz x).1) a
    rw [s] at v
    have l := link z a na
    exact ⟨by omega,by omega,pair_residue (un a na) z w⟩
  let I := fun a:Word 2 => (Fin.cons (0:F) a : Word 3)
  let O := fun a:Word 2 => (Fin.cons (1:F) a : Word 3)
  have on (a) : O a≠0 := cons_ne (Or.inl (by decide))
  have inn (a:Word 2) (na:a≠0) : I a≠0 := cons_ne (Or.inr na)
  have base (a:Word 2) := FourBits.array_spectrum (f:=H (O a)) (nn _) (outside a) (by
    intro z nz wt
    have lo := wz z nz
    rcases (show hammingNorm z=1 ∨ hammingNorm z=2 by omega) with w|w
    · exact un _ (on a) _ w
    have t := pair _ (on a) z w
    have m : (∑ u,H (O a) u)=8 := outside a
    omega)
  choose normal hw sat rest using base
  have satT (a:Word 2) : walsh (T (normal a)) (O a)=8 ∨ walsh (T (normal a)) (O a)= -8 := by
    have h := link (normal a) _ (on a); have := sat a; omega
  have fourN : hammingNorm ones=4 := by decide
  have nf : ones≠0 := by decide
  have tf : (∑ x,T ones x)=10 := by simpa [fourN] using tot ones nf
  have tri (z : Word 4) (w:hammingNorm z=3) (a : Word 2) (hz : normal a=z) :
      ∀ t,t≠0 → t≠O a → walsh (T z) t=0 := by
    have nz := no z (by omega)
    apply triple_unique (fun x => ⟨(bound z nz x).1,low z w x⟩) (by simpa [w] using tot z nz) (on a)
    exact hz ▸ satT a
  have oi : Function.Injective O := fun _ _ h => congrArg Fin.tail h
  have inj : Function.Injective normal := by
    intro a b eq
    by_contra ab
    let z := normal a
    have ae : normal a=z := rfl
    have be : normal b=z := eq.symm
    have zb : walsh (T z) (O b)=8 ∨ walsh (T z) (O b)= -8 := be ▸ satT b
    have za := satT a
    have shape : hammingNorm z=3 ∨ z=ones :=
      (by decide : ∀ t:Word 4,3≤hammingNorm t → hammingNorm t=3 ∨ t=ones) z (hw a)
    rcases shape with wt|u
    · have vanish := tri z wt a ae _ (on b) (fun h => ab (oi h).symm)
      omega
    · have aa : normal a=ones := u
      rw [aa] at za; rw [u] at zb
      exact ab (oi (full_unique (bound ones nf) unique4 tf (on a) (on b) za zb))
  let heavy := Finset.univ.filter (fun z:Word 4 => 3≤hammingNorm z)
  let used := Finset.univ.image normal
  have sub : used⊆heavy := by
    intro z hz; obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw a⟩
  have sizes : used.card=4 := by simp [used,Finset.card_image_of_injective _ inj,Quotient.card_word]
  have hs : heavy.card=5 := by decide
  have miss := Finset.card_sdiff_of_subset sub
  obtain ⟨m,hm⟩ := Finset.card_eq_one.mp (show (heavy \ used).card=1 by omega)
  have all_inner (a:Word 2) (na:a≠0) : walsh (H (I a)) ones=6 ∨ walsh (H (I a)) ones= -6 := by
    refine six_rows (nn _) (inside a na) (un _ (inn a na)) ?_ m ?_
    · intro z w
      have h := pair _ (inn a na) z w
      have mass : (∑ u,H (I a) u)=6 := inside a na
      omega
    · intro z w diff
      have mem : z∈used := by
        by_contra nu
        have h : z∈heavy \ used := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,nu⟩
        rw [hm,Finset.mem_singleton] at h; exact diff h
      obtain ⟨b,_,eq⟩ := Finset.mem_image.mp mem
      have ne : I a≠O b := fun h => (by decide : (0:F)≠1) (congrFun h 0)
      have v := tri z w b eq _ (inn a na) ne
      have l := link z _ (inn a na); omega
  apply quotient_obstruction (bound ones nf) tf
  · intro a na
    change 3∣walsh (T ones) (I a)
    have l := link ones _ (inn a na); have := all_inner a na; omega
  · intro a
    change 8∣walsh (T ones) (O a)
    have l := link ones _ (on a)
    by_cases eq : ones=normal a
    · have s := sat a; rw [←eq] at s; omega
    · have s := rest a ones nf eq; omega
end Binary60.Last
