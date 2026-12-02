import Binary60.W8Bridge
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem cut_four {n : ℕ} {C : BinaryCode n} (W : Submodule F (Module.Dual F C))
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) : ∀ x:cut C W, 4 ∣ hammingNorm x.val := by
  rintro ⟨_,x,h,rfl⟩
  exact four x

theorem short_on_line_weak (w8 : W8) {C : BinaryCode 60} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    {i j k} (line : IsLine C i j k) :
    let R := cut C (plane C i j)
    A R 0=48+A R 2 ∧ A R 1=15-2*A R 2 ∧
    (A R 2=0 ∨ A R 2=1 ∨ A R 2=2 ∨ A R 2=4) ∧ dup R (active R)=3+A R 2 := by
  obtain ⟨r,l⟩ := plane_cut hk hd line
  exact short_distribution_weak (weights6_of_W8 w8) r (cut_distance _ hd) l (cut_four _ four)

theorem short_on_line (kt : KT) {C : BinaryCode 60} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    {i j k} (line : IsLine C i j k) :
    let R := cut C (plane C i j)
    A R 0=48+A R 2 ∧ A R 1=15-2*A R 2 ∧
    (A R 2=0 ∨ A R 2=1 ∨ A R 2=2 ∨ A R 2=4) ∧ dup R (active R)=3+A R 2 :=
  short_on_line_weak (W8_of_KT kt) hk hd four line

theorem outside_zero {C : BinaryCode 60} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 28) (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    (c : C) (hi : 2<excess c.val) : lines C (outside c.val)=0 := by
  have nc : c≠0 := by rintro rfl; simp [excess_zero] at hi
  change (∑ i ∈ outside c.val, ∑ j ∈ outside c.val, ∑ k ∈ outside c.val, lineIndicator C i j k)=0
  apply Finset.sum_eq_zero; intro i ih
  apply Finset.sum_eq_zero; intro j jh
  apply Finset.sum_eq_zero; intro k kh
  unfold lineIndicator
  apply if_neg; intro line
  obtain ⟨hr,he⟩ := plane_cut hk hd (show IsLine C i j k from line)
  have iv : c.val i=0 := (Finset.mem_filter.mp ih).2
  have jv : c.val j=0 := (Finset.mem_filter.mp jh).2
  have mem : c∈(plane C i j).dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨z,rfl⟩
    change z 0 * c.val i + z 1 * c.val j=0
    simp [iv,jv]
  let y : cut C (plane C i j) := ⟨c.val,c,mem,rfl⟩
  have yn : y≠0 := fun hz => nc (Subtype.ext (congrArg (fun z : cut C (plane C i j) => z.val) hz))
  have b := (short_at_effective hr (cut_distance _ hd) he (cut_four _ four) y yn).2
  change excess c.val≤2 at b
  omega

theorem pair_ne {C : BinaryCode 60} {c : C} {j : Fin 60} (hj : c.val j≠0)
    {x : C} (hx : x∈(half C j).erase 0) : x≠0 ∧ x+c≠0 := by
  obtain ⟨h,hx⟩ := Finset.mem_erase.mp hx
  have hz : x.val j=0 := (Finset.mem_filter.mp hx).2
  refine ⟨h,fun e => hj ?_⟩
  have ev : x.val j+c.val j=0 := congrArg (fun y : C => y.val j) e
  simpa only [hz,zero_add] using ev

theorem high_word {n : ℕ} {C : BinaryCode n} {i : ℕ} (h : 0<A C i) :
    ∃ c:C, c≠0 ∧ excess c.val=i := by
  obtain ⟨c,hc⟩ := count_pos.mp (show 0<wordCount C (28+4*i) by exact_mod_cast h)
  refine ⟨c,?_,?_⟩
  · rintro rfl; simp at hc; omega
  · unfold excess; rw [hc]; push_cast; omega

theorem count_of_excess {n : ℕ} {C : BinaryCode n} (four : ∀ x:C, 4 ∣ hammingNorm x.val)
    (x : C) {i : ℕ} (h : excess x.val=i) : 0<A C i := by
  have hw := weight_eq (four x)
  have hp := count_pos.mpr (show ∃ x:C, hammingNorm x.val=28+4*i from ⟨x,by omega⟩)
  exact_mod_cast hp

theorem high_B_bound {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (h : 0<A C 4) : 52≤lines C Finset.univ := by
  obtain ⟨c,hn,hc⟩ := high_word h
  obtain ⟨j,hj⟩ := coordinate_one hn
  obtain ⟨hf,pi⟩ := projective hk hd
  let t := fun x:C => excess x.val
  obtain ⟨a,b⟩ := local_pair hk hf pi four c j hj
  have v (x : C) (hx : x∈(half C j).erase 0) :
      2*(t x*t (x+c))≤t x*t (x+c)*(t x+t (x+c)) := by
    obtain ⟨p,q⟩ := pair_ne (C:=C) (c:=c) (j:=j) (x:=x) hj hx
    have pa := (excess_bounds hk hd four x p).1
    have qa := (excess_bounds hk hd four (x+c) q).1
    change 0≤t x at pa
    change 0≤t (x+c) at qa
    by_cases u : t x=0
    · simp [u]
    by_cases w : t (x+c)=0
    · simp [w]
    have := mul_le_mul_of_nonneg_left (show (2:ℤ)≤t x+t (x+c) by omega) (mul_nonneg pa qa)
    linarith only [this]
  have e := Finset.sum_le_sum v
  simp only [←Finset.mul_sum,t] at e
  dsimp only at a b
  rw [a,b,hc] at e
  have := lines_nonneg C (outside c.val)
  norm_num1 at e
  omega

theorem no_twenty {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (hz : A C 4=0) : A C 3≠20 := by
  intro h
  obtain ⟨_,_,dist,lb⟩ := distribution hk hd four
  rw [hz,h] at lb dist
  have zero2 : A C 2=0 := by omega
  obtain ⟨c,hn,hc⟩ := high_word (show 0<A C 3 by omega)
  obtain ⟨j,hj⟩ := coordinate_one hn
  obtain ⟨hf,pi⟩ := projective hk hd
  let t := fun x:C => excess x.val
  have digit (x : C) (hx : x≠0) : t x=0 ∨ t x=1 ∨ t x=3 := by
    have e := excess_bounds hk hd four x hx
    have n2 : t x≠2 := fun hh => (not_lt_of_ge zero2.le) (count_of_excess four x (i:=2) hh)
    have n4 : t x≠4 := fun hh => (not_lt_of_ge hz.le) (count_of_excess four x (i:=4) hh)
    dsimp [t] at *; omega
  let P := (half C j).erase 0
  have multiple (x : C) (hx : x∈(half C j).erase 0) : (6:ℤ) ∣ t x*t (x+c)*(t x+t (x+c))-2*(t x*t (x+c)) := by
    have hx' : x≠0 ∧ x∈half C j := Finset.mem_erase.mp hx
    have u := hx'.1
    have v : x+c≠0 := by
      intro h
      have eq : x.val j+c.val j=0 := congrArg (fun z:C => z.val j) h
      apply hj
      simpa only [(Finset.mem_filter.mp hx'.2).2,zero_add] using eq
    rcases digit x u with a|a|a <;> rcases digit (x+c) v with b|b|b <;> rw [a,b] <;> decide
  have tot := Finset.dvd_sum multiple
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at tot
  obtain ⟨a,b⟩ := local_pair hk hf pi four c j hj
  change 6 ∣ (∑ x ∈ P,excess x.val*excess (x+c).val*(excess x.val+excess (x+c).val)) -
      2*∑ x ∈ P,excess x.val*excess (x+c).val at tot
  have out := outside_zero hk hd four c (by rw [hc]; decide)
  rw [a,b] at tot
  dsimp only at tot
  rw [hc,out,lb] at tot
  norm_num at tot

theorem distribution_six {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x:C, 4 ∣ hammingNorm x.val) (h64 : 64≤mass (fun x:C => cubic x.val)) :
    (A C 3=10 ∧ A C 4=1) ∨ (12≤A C 3 ∧ A C 3≤19 ∧ A C 4=0) := by
  have m := cubic_mass hk hd four
  obtain ⟨_,_,a,b⟩ := distribution hk hd four
  have nz (i : ℕ) : 0≤A C i := by exact_mod_cast Nat.zero_le (wordCount C (28+4*i))
  have h2 := nz 2; have h3 := nz 3; have h4 := nz 4
  have h52 := high_B_bound hk hd four
  have n20 := no_twenty hk hd four
  omega
end Binary60
