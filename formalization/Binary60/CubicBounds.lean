import Binary60.SupportBounds
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

private def score (w : ℕ) : ℤ := (((1:F)+(w/4:ℕ)).val:ℤ) + (if w=40 then 4 else 0)

private theorem score_total {C : BinaryCode 60} (hs : support60 C) :
    (∑ x:C, score (hammingNorm x.val))=(mass (fun x:C => cubic x.val):ℤ)+4*A C 3 := by
  change (∑ x:C, (((cubic x.val).val:ℤ)+(if hammingNorm x.val=40 then 4 else 0)))=_
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [mass,Nat.cast_sum]
  · rw [← Finset.sum_filter]
    simp [A,wordCount,mul_comm]

private def weights : List ℕ := [28,32,36,40,44]

private theorem scalar_pair : ∀ a ∈ weights, ∀ b ∈ weights,
    ((1:F)+(a/4:ℕ)) = (1+(b/4:ℕ)) →
    score a+score b ≤ 2*((((a:ℤ)-28)/4)*(((b:ℤ)-28)/4)) := by decide

theorem no_period_at_56 {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (hm : mass (fun x:C => cubic x.val)=56) :
    ¬HasPeriods (fun x:C => cubic x.val) 1 := by
  rintro ⟨f,inj,per⟩
  let c := f (fun _ => 1)
  have hn : c≠0 := by
    intro h
    have eq : (fun _ : Fin 1 => (1:F))=0 := inj (h.trans f.map_zero.symm)
    have bad := congrFun eq 0
    exact (by decide : (1:F)≠0) bad
  obtain ⟨j,hj⟩ := coordinate_one hn
  have hs := support_of_four hk hd four
  have ws (x:C) (h : x≠0) : hammingNorm x.val∈weights := by
    have s := hs x
    have z : hammingNorm x.val≠0 := fun e => h (Subtype.ext (hammingNorm_eq_zero.mp e))
    simpa only [Finset.mem_insert,Finset.mem_singleton,z,false_or,weights,List.mem_cons,
      List.not_mem_nil,or_false] using s
  have v (x : C) (hx : x∈(half C j).erase 0) :
      score (hammingNorm x.val)+score (hammingNorm (x+c).val) ≤
      2*(excess x.val*excess (x+c).val) := by
    obtain ⟨p,q⟩ := pair_ne (C:=C) (c:=c) (j:=j) (x:=x) hj hx
    exact scalar_pair _ (ws _ p) _ (ws _ q) (per x (fun _ => 1)).symm
  have ineq := Finset.sum_le_sum v
  rw [← Finset.mul_sum] at ineq
  obtain ⟨full,proj⟩ := projective hk hd
  have e := (local_pair hk full proj four c j hj).1
  rw [e] at ineq
  let s := fun x:C => score (hammingNorm x.val)
  have all := split_sum c j hj s
  have ct := score_total hs
  have remove := Finset.sum_erase_add (s:=half C j) (fun x:C => s x+s (x+c)) (by simp [half] : (0:C) ∈ half C j)
  change (∑ x:C,s x)=_ at ct
  rw [←all,ct,hm] at remove
  change (∑ x ∈ (half C j).erase 0,(s x+s (x+c)))≤2*(40-9*excess c.val) at ineq
  have szero : s 0=1 := by change score (hammingNorm (0:Word 60))=1; rw [hammingNorm_zero]; decide
  simp only [zero_add,szero] at remove
  change (∑ x ∈ (half C j).erase 0,(s x+s (x+c)))+ (1+score (hammingNorm c.val))=_ at remove
  have bit : cubic c.val=1 := by simpa only [c,zero_add,Submodule.coe_zero,cubic,hammingNorm_zero,Nat.zero_div,Nat.cast_zero,add_zero] using per 0 (fun _ => 1)
  have wc := ws c hn
  simp only [weights,List.mem_cons,List.not_mem_nil,or_false] at wc
  have mass := cubic_mass hk hd four
  have lb := (distribution hk hd four).2.2.2
  have hi := high_B_bound hk hd four
  rcases wc with w|w|w|w|w <;> simp only [cubic,w] at bit <;> first
    | exact (by decide : ¬((1:F)+((28/4:ℕ):F)=1)) bit
    | exact (by decide : ¬((1:F)+((36/4:ℕ):F)=1)) bit
    | exact (by decide : ¬((1:F)+((44/4:ℕ):F)=1)) bit
    | (simp only [excess,w] at ineq; rw [w] at remove; norm_num1 at ineq; rw [show score 32=1 by decide] at remove; omega)
    | (simp only [excess,w] at ineq; rw [w] at remove; norm_num1 at ineq; rw [show score 40=5 by decide] at remove; omega)

theorem cubic_mass_lower_weak (w8 : W8) {C : BinaryCode 60} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val) :
    64≤mass (fun x:C => cubic x.val) := by
  by_contra! h
  have eq := cubic_mass hk hd four
  have nonneg (i : ℕ) : 0≤A C i := by exact_mod_cast Nat.zero_le (wordCount C (28+4*i))
  have n3 := nonneg 3; have n4 := nonneg 4
  obtain ⟨m,p⟩|⟨m,p⟩|⟨m,p⟩ := periods_of_W8 w8 hk four (by omega) h
  · exact no_five_periods (support_of_four hk hd four) p
  · exact no_three_periods_at_48 hk hd four m p
  · exact no_period_at_56 hk hd four m p

theorem cubic_mass_lower (kt : KT) {C : BinaryCode 60} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val) :
    64≤mass (fun x:C => cubic x.val) :=
  cubic_mass_lower_weak (W8_of_KT kt) hk hd four

theorem candidates_six_weak (w8 : W8) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) :
    (A C 3=10 ∧ A C 4=1) ∨ (12≤A C 3 ∧ A C 3≤19 ∧ A C 4=0) :=
  distribution_six hk hd four (cubic_mass_lower_weak w8 hk hd four)

theorem candidates_six (kt : KT) {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) :
    (A C 3=10 ∧ A C 4=1) ∨ (12≤A C 3 ∧ A C 3≤19 ∧ A C 4=0) :=
  candidates_six_weak (W8_of_KT kt) hk hd four

end Binary60
