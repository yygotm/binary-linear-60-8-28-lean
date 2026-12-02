import Binary60.Reduction
import CodeArithmetic.Quadratic

set_option maxRecDepth 16384
namespace Binary60
open BinaryBasics CodeArithmetic Binary58
open scoped BigOperators Classical

theorem degree_comp {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (e : V →+ W) (d : ℕ) {q : W → F} (h : degreeLE d q) : degreeLE d (q ∘ e) := by
  induction d generalizing q with
  | zero =>
    intro a x
    simpa only [diff,Function.comp_apply,map_add] using h (e a) (e x)
  | succ d ih =>
    intro a
    have eq : diff a (q ∘ e) = (diff (e a) q) ∘ e := by ext x; simp [diff]
    rw [eq]; exact ih (h (e a))

/-- Each active coordinate of a linear image is balanced on every translate. -/
theorem coset_weight {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] {n : ℕ}
    (f : V →ₗ[F] Word n) (y : Word n) :
    2 * (∑ v : V, (hammingNorm (f v+y):ℤ)) ≤
      (Fintype.card V:ℤ)*(2*(n:ℤ)-(effective f.range:ℤ)) := by
  classical
  let N : ℤ := Fintype.card V
  let activeBit (i : Fin n) : ℤ := if ∃ x : f.range, x.val i≠0 then 1 else 0
  have act : (effective f.range:ℤ) = ∑ i, activeBit i := by
    simp only [effective,activeBit,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have one (i : Fin n) :
      2*(∑ v : V, (((f v+y) i).val:ℤ)) ≤ N*(2-activeBit i) := by
    let ev : V →+ F := { toFun v := f v i, map_zero' := by simp, map_add' a b := by simp }
    have sg := char_sum ev
    have bit (v : V) : 2*(((f v+y) i).val:ℤ)=1-sign (ev v)*sign (y i) := by
      rw [←sign_add, signed_bit]; change 2*(((ev v+y i).val):ℤ)=_; ring
    rw [Finset.mul_sum]; simp_rw [bit]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,sg]
    by_cases h : ∃ x : f.range, x.val i≠0
    · obtain ⟨⟨_,v,rfl⟩,hv⟩ := h
      have ne : ev≠0 := fun e => hv (DFunLike.congr_fun e v)
      have ac : activeBit i=1 := if_pos ⟨⟨_,v,rfl⟩,hv⟩
      simp [ac,ne,N]
    · simp only [activeBit,if_neg h,sub_zero]
      have signRange : sign (y i)=1 ∨ sign (y i)= -1 := by unfold sign; split <;> simp
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,N]
      split_ifs <;> rcases signRange with h'|h' <;> rw [h'] <;>
        nlinarith [Int.natCast_nonneg (Fintype.card V)]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  rw [← Finset.mul_sum,Finset.sum_comm] at h
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,←act] at h
  simpa only [norm_eq_sum,Nat.cast_sum,N,mul_comm (n:ℤ) 2] using h

/-- Any nonempty small quadratic slice of an eight-dimensional space has
a six-dimensional translation space. Only the Gaussian square is needed. -/
theorem small_quadratic {q : Word 8 → F} (deg : degreeLE 2 q) (pos : 0 < mass q) (low : mass q ≤ 90) :
    ∃ K : Submodule F (Word 8), Module.finrank F K=6 ∧ ∀ a : K, ∀ x, q (x+a.val)=q x := by
  let B := polarMap deg
  let K := B.ker
  have hp : HasPolar q B := hasPolar_of_degree deg
  have gs := gauss_squared hp
  have sw : (∑ x, sign (q x)) = 256-2*(mass q:ℤ) := by simpa only [mass,Nat.cast_sum,show (2:ℤ)^8=256 by decide] using signed_weight q
  rw [sw] at gs
  let r := Module.finrank F B.range
  have rk := B.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at rk
  change r + Module.finrank F K = 8 at rk
  change (256-2*(mass q:ℤ))^2=0 ∨ (256-2*(mass q:ℤ))^2=2^(16-r) at gs
  have tab : ∀ m : Fin 91, ∀ k : Fin 9, 0 < m.val →
      ((256-2*(m.val:ℤ))^2=0 ∨ (256-2*(m.val:ℤ))^2=2^(16-k.val)) → k.val=2 := by decide
  have hr : r=2 := tab ⟨mass q,Nat.lt_succ_of_le low⟩ ⟨r,by omega⟩ pos gs
  refine ⟨K,by omega,?_⟩
  intro a
  have step (x : Word 8) : q (x+a.val)=q x+(q a.val+q 0) := by
    rw [hp,show B a.val=0 from a.property]; simp [dot]
  by_cases h : q a.val+q 0=0
  · simpa only [h,add_zero] using step
  have s := Equiv.sum_comp (Equiv.addRight a.val) (fun x => sign (q x))
  change (∑ x, sign (q (x+a.val))) = ∑ x, sign (q x) at s
  have neg (x : Word 8) : sign (q (x+a.val)) = -sign (q x) := by
    rw [step,sign_add,show sign (q a.val+q 0)= -1 from if_neg h,mul_neg_one]
  simp_rw [neg] at s
  rw [Finset.sum_neg_distrib,sw] at s
  omega

private theorem sum_off_zero {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (h : Fintype.card G = 256) :
    (∑ v : G, if v=0 then (0:ℤ) else 28) = 255*28 := by
  classical
  have eq : (Finset.univ.filter fun v : G => ¬ v=0) = Finset.univ.erase 0 := by ext; simp
  simp [Finset.sum_ite,eq,Finset.card_erase_of_mem,h]

set_option maxHeartbeats 600000 in
theorem four_divisible (d14 : D14) {C : BinaryCode 60} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 28) (even : ∀ x : C, 2 ∣ hammingNorm x.val)
    (x : C) : 4 ∣ hammingNorm x.val := by
  let e : Word 8 ≃ₗ[F] C := (Module.finBasisOfFinrankEq F C hk).equivFun.symm
  let q := fun x : Word 8 => ((hammingNorm (e x).val / 2 : ℕ) : F)
  have deg : degreeLE 2 q := degree_comp (q:=fun y : C => ((hammingNorm y.val / 2 : ℕ) : F)) e.toLinearMap.toAddMonoidHom 2 (halfWeight_degree C even)
  have nonzero (v : Word 8) (hv : q v≠0) : 34 ≤ hammingNorm (e v).val := by
    have lo := hd _ (e v).property (by intro h; apply hv; simp [q,h])
    have ne := no_weight30 d14 hk hd (e v)
    have ev := even (e v)
    change ((hammingNorm (e v).val / 2 : ℕ) : ZMod 2) ≠ 0 at hv
    have hh : ((hammingNorm (e v).val / 2):ℕ)%2≠0 := by
      intro h; apply hv; apply ZMod.val_injective; simpa [ZMod.val_natCast] using h
    omega
  have surplus (v : Word 8) : 6*((q v).val:ℤ)+(if v=0 then 0 else 28) ≤ (hammingNorm (e v).val:ℤ) := by
    by_cases hz : v=0
    · simp [hz,q]
    rw [if_neg hz]
    have lo := hd _ (e v).property (fun h => hz (e.injective ((Subtype.ext h).trans e.map_zero.symm)))
    by_cases hq : q v=0
    · simp [hq]; omega
    have hi := nonzero v hq
    have hh := (q v).val_lt
    change (q v).val<2 at hh
    omega
  have first := first_moment (projective hk hd).1
  rw [show Module.finrank F C=8 from hk] at first
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => surplus v)
  have se := e.toEquiv.sum_comp (fun y : C => (hammingNorm y.val:ℤ))
  change (∑ v : Word 8, (hammingNorm (e v).val:ℤ)) = _ at se
  rw [se,Finset.sum_add_distrib,← Finset.mul_sum] at sum
  have mcast : (mass q:ℤ) = ∑ v, ((q v).val:ℤ) := by simp only [mass,Nat.cast_sum]
  have con : (∑ v : Word 8, if v=0 then (0:ℤ) else 28) = 255*28 := sum_off_zero (by simp [Fintype.card_fun,Word])
  rw [←mcast,con] at sum
  norm_num1 at first sum
  have low : mass q ≤ 90 := by omega
  by_contra hn
  let y := e.symm x
  have qy : q y≠0 := by
    intro z; have eq := congrArg ZMod.val z
    simp only [q,y,LinearEquiv.apply_symm_apply,ZMod.val_natCast,ZMod.val_zero] at eq
    have := even x; omega
  have positive : 0 < mass q := by
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun v => (q v).val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    have : (q y).val ≠ 0 := by simpa using qy
    change 0 < ∑ v, (q v).val
    omega
  obtain ⟨K,rk,period⟩ := small_quadratic deg positive low
  let f := C.subtype.comp (e.toLinearMap.comp K.subtype)
  have inj : Function.Injective f := C.subtype_injective.comp (e.injective.comp K.subtype_injective)
  have cardK : Fintype.card K=64 := by rw [Module.card_eq_pow_finrank (K:=F),rk]; decide
  have dist : HasMinDistanceAtLeast f.range 28 := by
    rintro _ ⟨v,rfl⟩; exact hd _ (e v.val).property
  have r : rank f.range=6 := (LinearMap.finrank_range_of_inj inj).trans rk
  have length := griesmer f.range 28 dist
  change g (rank f.range) 28 ≤ _ at length
  rw [r] at length; norm_num [g] at length
  have cos := coset_weight f (e y).val
  rw [cardK] at cos
  have bound (v : K) : (34:ℤ) ≤ hammingNorm (f v+(e y).val) := by
    have hv := nonzero (y+v.val) (by rwa [period])
    simpa [f,map_add,add_comm] using (show (34:ℤ) ≤ hammingNorm (e (y+v.val)).val by exact_mod_cast hv)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => bound v)
  simp only [Finset.sum_const,Finset.card_univ,cardK,nsmul_eq_mul] at b
  norm_num1 at b cos
  omega
end Binary60
