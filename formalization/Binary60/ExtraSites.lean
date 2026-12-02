import Binary60.FiberRows
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem mult_four {n} (f : Word 4 →ₗ[F] Word n) (inj : Function.Injective f)
    (dist : HasMinDistanceAtLeast f.range 28) (fullLen : effective f.range=53)
    (div : ∀ x:f.range,4∣hammingNorm x.val) (ξ : Word 4) (nz : ξ≠0) :
    mult f ξ=3 ∨ mult f ξ=4 := by
  let e := LinearEquiv.ofInjective f inj
  have rank : Binary58.rank f.range=4 := by rw [Binary58.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]
  obtain ⟨w,s⟩ := short_simplex rank dist div (Or.inl ⟨rfl,fullLen⟩)
  rw [fullLen] at s
  obtain ⟨v,vn,uv⟩ := unique_32 (show wordCount f.range 32=1 by omega)
  let a := e.symm v
  have an : a≠0 := fun eq => vn (e.symm.injective (eq.trans e.symm.map_zero.symm))
  have wt (x:Word 4) (hn:x≠0) : hammingNorm (e x).val=if x=a then 32 else 28 := by
    by_cases h : x=a
    · rw [if_pos h]; exact (uv _).mpr (h ▸ e.apply_symm_apply v)
    rw [if_neg h]
    rcases w (e x) (fun eq => hn (e.injective (eq.trans e.map_zero.symm))) with u|u
    · exact u
    · exact (h (e.injective (((uv _).mp u).trans (e.apply_symm_apply v).symm))).elim
  have p := (unique_slice e a an wt div).2 ξ nz
  have feq : f.range.subtype.comp e.toLinearMap=f := by ext; rfl
  rw [feq,mult_zero_sign] at p
  rcases FourBits.sign_cases (dot ξ a) with h|h <;> rw [h] at p <;> omega

theorem cons_zero_iff {k} (b:F) (a:Word k) : (Fin.cons b a : Word (k+1))=0 ↔ b=0 ∧ a=0 := by
  constructor
  · intro e; exact ⟨congrFun e 0,congrArg Fin.tail e⟩
  · rintro ⟨rfl,rfl⟩; ext i; exact Fin.cases rfl (fun _ => rfl) i

namespace Frame
variable {C : BinaryCode 60} {p : Fin 60}
private theorem augmented_info (fr : Frame C p 4) (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4∣hammingNorm x.val) (e : Word 3 ≃ₗ[F] fr.kernelCode)
    (y:C) (i:Fin 4) (ev : fr.eval y=(0,Pi.single i 1)) :
    let f := fr.encoder e
    let E := augment f y.val
    let s := fr.sites.filter (fun j => y.val j=0)
    effective E.range=53 ∧ (Finset.univ.filter (fun j => mask E j=0))=s ∧
    3≤mult E (Fin.cons 1 (0:Word 3)) := by
  let f := fr.encoder e
  let E := augment f y.val
  let s := fr.sites.filter (fun j => y.val j=0)
  have fu : Function.Injective f := C.subtype_injective.comp ((Submodule.inclusion_injective fr.kernel_le).comp e.injective)
  have yn : y.val∉f.range := by
    rintro ⟨x,hx⟩; have eq : fr.embed (e x)=y := Subtype.ext hx
    have v := fr.eval_embed (e x); rw [eq,ev] at v
    have z : (Pi.single i (1:F):Word 4)=0 := congrArg Prod.snd v
    have bad := congrFun z i; simp at bad
  have inj : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro x hx
    change x 0 • y.val+f (Fin.tail x)=0 at hx
    have h : x 0=0 := by
      rcases (by decide : ∀ b:F,b=0 ∨ b=1) (x 0) with h|h
      · exact h
      rw [h,one_smul] at hx
      exact (yn ⟨_,((CodeArithmetic.add_eq_zero_iff_eq _ _).mp hx).symm⟩).elim
    rw [h,zero_smul,zero_add] at hx
    have t := fu (hx.trans f.map_zero.symm)
    rw [←tail_eta x,h,t]; ext j; exact Fin.cases rfl (fun _ => rfl) j
  have sub : E.range≤C := by
    rintro _ ⟨x,rfl⟩
    exact C.add_mem (C.smul_mem _ y.property) (fr.kernel_le (e (Fin.tail x)).property)
  have d : HasMinDistanceAtLeast E.range 28 := fun x hx => hd _ (sub hx)
  have r : rank E.range=4 := by rw [rank,LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]
  have dv (x:E.range) : 4∣hammingNorm x.val := four ⟨x.val,sub x.property⟩
  have gr := griesmer E.range 28 d; change g (rank E.range) 28≤_ at gr
  rw [r] at gr; norm_num [g] at gr
  have size := fr.card_sites (projective hk hd).1 (projective hk hd).2
  have sm := fr.signed_sites (projective hk hd).1 (projective hk hd).2 y _ ev
  have wt : hammingNorm (Pi.single i (1:F):Word 4)=1 :=
    (by decide : ∀ j:Fin 4,hammingNorm (Pi.single j (1:F):Word 4)=1) i
  rw [wt] at sm
  have scard : s.card=7 := by
    have pp (j : Fin 60) : 2*(if y.val j=0 then 1 else 0 : ℤ)=sign (y.val j)+1 := by unfold sign; split <;> decide
    have h := Finset.sum_congr (s₁:=fr.sites) rfl (fun j _ => pp j)
    rw [←Finset.mul_sum,Finset.sum_add_distrib,sm] at h
    simp only [Finset.sum_const,size,nsmul_eq_mul,mul_one] at h
    have c : (s.card:ℤ)=7 := by
      dsimp [s]; rw [Finset.card_filter,Nat.cast_sum]; simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]; omega
    omega
  let Z := Finset.univ.filter (fun j => mask E j=0)
  have incl : s⊆Z := by
    intro j hj; obtain ⟨site,h⟩ := Finset.mem_filter.mp hj
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp site
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    rw [show mask E (fr.site u)=_ from augment_cons f y.val _,cons_zero_iff]
    exact ⟨h,fr.zero_on_site e u⟩
  have m := mult_zero E; change Z.card+effective E.range=60 at m
  have le := Finset.card_le_card incl
  have el : effective E.range=53 := by omega
  have eq := Finset.eq_of_subset_of_card_le incl (by omega)
  have cap := mult_four E inj d el dv (Fin.cons 1 (0:Word 3)) (cons_ne (Or.inl (by decide)))
  exact ⟨el,eq.symm,by change 3≤mult E _; omega⟩

theorem extra_sites (fr : Frame C p 4) (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4∣hammingNorm x.val) (e : Word 3 ≃ₗ[F] fr.kernelCode)
    (Y : Word 4 →ₗ[F] C) (sec : ∀ z,fr.eval (Y z)=(0,z)) :
    let f := fr.encoder e
    let H := Finset.univ.filter (fun j => mask f j=0)
    let extra := H \ fr.sites
    (extra.card=1 ∨ extra.card=2) ∧ extra.card+effective fr.kernelCode=51 ∧
    ∀ z, (∑ x,fr.slice e Y z x)= -5+4*(hammingNorm z:ℤ)-(extra.card:ℤ)*sign (∑ i,z i) := by
  let f := fr.encoder e
  let H := Finset.univ.filter (fun j => mask f j=0)
  let A := H \ fr.sites
  have sub : fr.sites⊆H := by
    rintro j hj; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fr.zero_on_site e u⟩
  have sz := fr.card_sites (projective hk hd).1 (projective hk hd).2
  have cnt : A.card=H.card-fr.sites.card := Finset.card_sdiff_of_subset sub
  have total := mult_zero f; change H.card+effective (fr.encoder e).range=60 at total; rw [fr.encode_range] at total
  have r := (fr.independent hk hd (by decide)).2
  have gr := griesmer fr.kernelCode 28 (fr.kernel_distance hd); change g (rank fr.kernelCode) 28≤_ at gr
  rw [r] at gr; norm_num [g] at gr
  have hlen : A.card+effective fr.kernelCode=51 := by have := Finset.card_le_card sub; omega
  have hmin : 1≤A.card := by
    let y := Y (Pi.single 0 1)
    let E := augment f y.val
    obtain ⟨len,_,cap⟩ := fr.augmented_info hk hd four e y 0 (sec _)
    change effective E.range=53 at len
    change 3≤mult E (Fin.cons 1 (0:Word 3)) at cap
    have m := mult_zero E; rw [len] at m
    have h := (bit_fibers f y.val 0).1
    change (H.card:ℤ)=mult E (Fin.cons 0 (0:Word 3))+mult E (Fin.cons 1 (0:Word 3)) at h
    rw [show (Fin.cons (0:F) (0:Word 3):Word 4)=0 by decide] at h
    omega
  refine ⟨by change A.card=1 ∨ A.card=2; omega,hlen,?_⟩
  intro z
  have row (j : Fin 60) (hj:j∈A) : mask (C.subtype.comp Y) j=(fun _ => 1 : Word 4) := by
    obtain ⟨mu,out⟩ := Finset.mem_sdiff.mp hj
    have u0 : mask f j=0 := (Finset.mem_filter.mp mu).2
    funext i
    let y := Y (Pi.single i 1)
    have h := (fr.augmented_info hk hd four e y i (sec _)).2.1
    change y.val j=1
    rcases (by decide : ∀ b:F,b=0 ∨ b=1) (y.val j) with v|v
    · exfalso; apply out
      have mem : mask (augment f y.val) j=0 := by rw [augment_cons,cons_zero_iff]; exact ⟨v,u0⟩
      have hh : j∈Finset.univ.filter (fun t => mask (augment f y.val) t=0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩
      rw [h] at hh
      exact (Finset.mem_filter.mp hh).1
    · exact v
  have extra (j) (h:j∈A) : (Y z).val j=∑ i,z i := by
    have eq := eval_mask (C.subtype.comp Y) j z; rw [row j h] at eq
    simpa [dot] using eq
  have hsum := fr.signed_sites (projective hk hd).1 (projective hk hd).2 (Y z) _ (sec _)
  have sep := Finset.sum_sdiff sub (f:=fun j => sign ((Y z).val j))
  have sa : (∑ j∈A,sign ((Y z).val j))=(A.card:ℤ)*sign (∑ i,z i) := by
    rw [Finset.sum_congr rfl (fun j h => congrArg sign (extra j h))]; simp
  change (∑ j∈A,sign ((Y z).val j))+_= _ at sep
  rw [sa,hsum] at sep
  have fzero : fiberSum f (Y z).val 0=(∑ j∈H,sign ((Y z).val j)) := by rw [show H=_ from rfl,Finset.sum_filter]; rfl
  have t := slice_transform f (Y z).val (fun x => four (Y z+fr.embed (e x))) 0
  rw [if_pos rfl,fzero,←sep,FourBits.walsh_zero] at t
  change (∑ x,sliceT f (Y z).val x)= -5+4*(hammingNorm z:ℤ)-(A.card:ℤ)*sign (∑ i,z i)
  norm_num1 at t
  linarith only [t]
end Frame
end Binary60
