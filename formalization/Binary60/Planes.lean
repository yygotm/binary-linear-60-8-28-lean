import Binary60.Slices
import Binary60.Spectrum
namespace Binary60
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

def lineMap {V : Type*} [AddCommGroup V] [Module F V] (a b : V) : Word 2 →ₗ[F] V where
  toFun z := z 0 • a + z 1 • b
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' r z := by simp [smul_add,smul_smul]

private theorem twice_zero {V : Type*} [AddCommGroup V] [Module F V] (x : V) : x+x=0 := by
  calc x+x=(1+1:F) • x := by rw [add_smul,one_smul]
       _=0 := by rw [show (1+1:F)=0 by decide,zero_smul]

theorem lineMap_inj {V : Type*} [AddCommGroup V] [Module F V] {a b : V}
    (ha : a≠0) (hb : b≠0) (hab : a≠b) : Function.Injective (lineMap a b) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  change z 0 • a + z 1 • b=0 at hz
  have bit : ∀ w : F, w=0 ∨ w=1 := by decide
  have bad : a+b≠0 := by
    intro he
    apply hab
    calc a=a+(b+b) := by rw [twice_zero,add_zero]
         _=b := by rw [←add_assoc,he,zero_add]
  rcases bit (z 0) with h₀|h₀ <;> rcases bit (z 1) with h₁|h₁ <;>
    simp [h₀,h₁,ha,hb,bad] at hz
  funext i; fin_cases i <;> assumption

theorem mem_lineMap {V : Type*} [AddCommGroup V] [Module F V] {a b x : V} :
    x∈(lineMap a b).range ↔ x=0 ∨ x=a ∨ x=b ∨ x=a+b := by
  constructor
  · rintro ⟨z,rfl⟩
    have bit : ∀ w : F, w=0 ∨ w=1 := by decide
    rcases bit (z 0) with h|h <;> rcases bit (z 1) with h'|h' <;> simp [lineMap,h,h']
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,map_zero _⟩
    · exact ⟨![1,0],by simp [lineMap]⟩
    · exact ⟨![0,1],by simp [lineMap]⟩
    · exact ⟨![1,1],by simp [lineMap]⟩

def IsLine {n : ℕ} (C : BinaryCode n) (i j k : Fin n) : Prop :=
  i<j ∧ j<k ∧ column C i+column C j+column C k=0

theorem has_line {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    (four : ∀ x : C, 4 ∣ hammingNorm x.val) : ∃ i j k, IsLine C i j k := by
  by_contra! h
  have z := third_by_lines_on (projective hk hd).1 Finset.univ
  have no : noTriple C Finset.univ := by
    intro i _ j _ k _ eq
    have distinct (a b d : Fin 60) (e : column C a+column C b+column C d=0) : a≠b := by
      rintro rfl
      apply (projective hk hd).1 d
      ext x
      have val : x.val a+x.val a+x.val d=0 := DFunLike.congr_fun e x
      exact (by decide : ∀ u v : F, u+u+v=0 → v=0) _ _ val
    have rel (a b d : Fin 60) (ha : a<b) (hb : b<d) (he : column C a+column C b+column C d=0) :
        False := h a b d ⟨ha,hb,he⟩
    have ij := distinct i j k eq
    have ik := distinct i k j (by simpa [add_comm,add_assoc,add_left_comm] using eq)
    have jk := distinct j k i (by simpa [add_comm,add_assoc,add_left_comm] using eq)
    rcases lt_or_gt_of_ne ij with a|a <;> rcases lt_or_gt_of_ne ik with b|b <;>
      rcases lt_or_gt_of_ne jk with c|c <;> first
      | exact rel _ _ _ a c (by simpa [add_comm,add_assoc,add_left_comm] using eq)
      | exact rel _ _ _ b c (by simpa [add_comm,add_assoc,add_left_comm] using eq)
      | exact rel _ _ _ a b (by simpa [add_comm,add_assoc,add_left_comm] using eq)
      | exact rel _ _ _ b a (by simpa [add_comm,add_assoc,add_left_comm] using eq)
      | exact rel _ _ _ c b (by simpa [add_comm,add_assoc,add_left_comm] using eq)
      | exact rel _ _ _ c a (by simpa [add_comm,add_assoc,add_left_comm] using eq)
      | omega
  rw [signed_third_zero no,hk] at z
  have := line_positive hk hd four
  omega

noncomputable def plane {n : ℕ} (C : BinaryCode n) (i j : Fin n) :=
  (lineMap (lincol C i) (lincol C j)).range

theorem plane_cut {C : BinaryCode 60} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 28)
    {i j k : Fin 60} (h : IsLine C i j k) :
    rank (cut C (plane C i j))=6 ∧ effective (cut C (plane C i j))=57 := by
  classical
  obtain ⟨hf,inj⟩ := projective hk hd
  obtain ⟨ij,jk,eq⟩ := h
  have nlin (d) : lincol C d≠0 := by intro e; apply hf d; ext x; exact DFunLike.congr_fun e x
  have linj : Function.Injective (lincol C) := by
    intro a b h; apply inj; ext x; exact DFunLike.congr_fun h x
  have rankW : Module.finrank F (plane C i j)=2 := by
    rw [plane,LinearMap.finrank_range_of_inj (lineMap_inj (nlin _) (nlin _) (fun h => (ne_of_lt ij) (linj h))),Module.finrank_fin_fun]
  have add : lincol C i + lincol C j = lincol C k := by
    ext x
    have v : x.val i+x.val j+x.val k=0 := DFunLike.congr_fun eq x
    exact (by decide : ∀ a b c : F, a+b+c=0 → a+b=c) _ _ _ v
  have sites : (Finset.univ.filter (fun z => lincol C z ∈ plane C i j))={i,j,k} := by
    ext z
    simp only [plane,Finset.mem_filter,Finset.mem_univ,true_and,mem_lineMap,add,Finset.mem_insert,
      Finset.mem_singleton,nlin, false_or,linj.eq_iff]
  have off := cut_length C (plane C i j)
  rw [sites] at off
  have diff₁ := ne_of_lt ij
  have diff₂ := ne_of_lt jk
  have diff₃ := ne_of_lt (ij.trans jk)
  simp [diff₁,diff₂,diff₃] at off
  have rk := rank_cut C (plane C i j)
  rw [rankW,hk] at rk
  omega
end Binary60
