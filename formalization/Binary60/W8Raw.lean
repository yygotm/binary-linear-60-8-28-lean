import Binary60.W8Degree
import Binary60.W8Bridge
namespace Binary60.Low
open CodeArithmetic BinaryBasics
open scoped BigOperators Classical

abbrev IndexSplit := (Fin 3 ⊕ Fin 5) ≃ Fin 8
def chart (e : IndexSplit) : (Word 3 × Word 5) ≃ₗ[F] Word 8 where
  toFun p i := Sum.elim p.1 p.2 (e.symm i)
  invFun z := (fun i => z (e (.inl i)),fun j => z (e (.inr j)))
  left_inv p := by ext i <;> simp
  right_inv z := by funext i; obtain ⟨u,rfl⟩ := e.surjective i; cases u <;> simp
  map_add' p q := by funext i; obtain ⟨u,rfl⟩ := e.surjective i; cases u <;> simp
  map_smul' a p := by funext i; obtain ⟨u,rfl⟩ := e.surjective i; cases u <;> simp

def heads (e : IndexSplit) (t : Finset (Fin 8)) := Finset.univ.filter fun i => e (.inl i) ∈ t
def tails (e : IndexSplit) (t : Finset (Fin 8)) := Finset.univ.filter fun i => e (.inr i) ∈ t

theorem sizes (e : IndexSplit) (t : Finset (Fin 8)) :
    (heads e t).card + (tails e t).card=t.card := by
  have h := e.sum_comp (fun i => if i∈t then 1 else (0:ℕ))
  rw [Fintype.sum_sum_type,Finset.sum_ite_mem] at h
  simp only [Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  simpa only [heads,tails,Finset.card_filter,Nat.cast_id] using h

theorem mono_chart (e : IndexSplit) (t : Finset (Fin 8)) (x : Word 3) (y : Word 5) :
    mono t (chart e (x,y)) = mono (heads e t) x * mono (tails e t) y := by
  have iff : (∀ i∈t,chart e (x,y) i=1) ↔ (∀ i∈heads e t,x i=1) ∧ (∀ i∈tails e t,y i=1) := by
    simp only [heads,tails,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [chart] using h (e (.inl i)) hi,
             fun j hj => by simpa [chart] using h (e (.inr j)) hj⟩
    · rintro ⟨hx,hy⟩ i hi
      obtain ⟨u,rfl⟩ := e.surjective i
      cases u with
      | inl j => simpa [chart] using hx j hi
      | inr j => simpa [chart] using hy j hi
  simp only [mono,iff]
  split_ifs <;> simp_all

def coefficient (e : IndexSplit) (A : Finset (Finset (Fin 8))) (I : Finset (Fin 3)) (y : Word 5) : F :=
  ∑ t ∈ A.filter (fun t => heads e t=I), mono (tails e t) y

theorem coefficient_degree (e : IndexSplit) (A : Finset (Finset (Fin 8)))
    (d : ∀ t∈A,t.card≤3) (I : Finset (Fin 3)) :
    degreeLE (3-I.card) (coefficient e A I) := by
  apply sumDeg
  intro t ht
  obtain ⟨mt,eq⟩ := Finset.mem_filter.mp ht
  have := sizes e t; rw [eq] at this
  apply monoDegBound (monoDegree _)
  have := d t mt; omega

theorem coefficient_sum (e : IndexSplit) (A : Finset (Finset (Fin 8))) (x : Word 3) (y : Word 5) :
    ∑ t ∈ A, mono t (chart e (x,y)) = ∑ I : Finset (Fin 3), mono I x * coefficient e A I y := by
  simp only [coefficient,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  simp [mono_chart]

theorem chosen_split (s : Finset (Fin 8)) (hs : s.card=3) :
    ∃ e : IndexSplit, (∀ i : Fin 3,e (.inl i) ∈ s) ∧ ∀ j : Fin 5,e (.inr j) ∉ s := by
  let a : Fin 3 ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  let b : Fin 5 ≃ {i : Fin 8 // i∉s} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl]; simp [hs])).symm
  exact ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl (·∈s)),fun i => (a i).property,fun j => (b j).property⟩

theorem top_coefficient {A : Finset (Finset (Fin 8))} {s} (hs : s∈A)
    (d : ∀ t∈A,t.card≤3) (deg : s.card=3) (e : IndexSplit)
    (hl : ∀ i : Fin 3,e (.inl i)∈s) (hr : ∀ j : Fin 5,e (.inr j)∉s) :
    ∀ y, coefficient e A Finset.univ y=1 := by
  have sh : heads e s=Finset.univ := by ext; simp [heads,hl]
  have st : tails e s=∅ := by ext; simp [tails,hr]
  have eq : A.filter (fun t => heads e t=Finset.univ)={s} := by
    ext t; simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨ht,h⟩
      have inc : s ⊆ t := by
        intro j hj
        obtain ⟨i,rfl⟩ := e.surjective j
        cases i with
        | inl i =>
          have hmem : i∈heads e t := h ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp hmem).2
        | inr i => exact (hr i hj).elim
      exact (Finset.eq_of_subset_of_card_le inc (deg.symm ▸ d t ht)).symm
    · rintro rfl; exact ⟨hs,sh⟩
  intro y; unfold coefficient; rw [eq,Finset.sum_singleton,st]; simp [mono]

theorem mono_product {n} (s : Finset (Fin n)) (x : Word n) : mono s x = ∏ i ∈ s,x i := by
  induction s using Finset.induction_on with
  | empty => simp [mono]
  | insert i s hi ih =>
    rw [show insert i s={i}∪s from rfl,←mono_mul,Finset.prod_union (by simpa using hi),Finset.prod_singleton,ih]
    rcases bitCases (x i) with h|h <;> simp [mono,h]

def raw (L Q : Fin 3 → Word 5 → F) (b : Word 5→F) (x : Word 3) (y : Word 5) : F :=
  x 0*x 1*x 2 + x 1*x 2*L 0 y + x 0*x 2*L 1 y + x 0*x 1*L 2 y +
  x 0*Q 0 y + x 1*Q 1 y + x 2*Q 2 y + b y

set_option maxRecDepth 8192 in
theorem raw_exists {f : Word 8→F} (hd : degreeLE 3 f) (hp : 0<mass f) (hw : mass f<64) :
    ∃ (e : IndexSplit) (L Q : Fin 3→Word 5→F) (b : Word 5→F),
      (∀ i,degreeLE 1 (L i)) ∧ (∀ i,degreeLE 2 (Q i)) ∧ degreeLE 3 b ∧
      ∀ x y, f (chart e (x,y))=raw L Q b x y := by
  obtain ⟨A,d,eq⟩ := anf_of_degree hd
  have ex : ∃ s∈A,s.card=3 := by
    by_contra! no
    have two : degreeLE 2 f := by
      rw [funext eq]
      exact sumDeg 2 A _ fun t ht => monoDegBound (monoDegree t) (by have := d t ht; have := no t ht; omega)
    have nonempty : (supp f).Nonempty := Finset.card_pos.mp ((card_supp f).symm ▸ hp)
    obtain ⟨v,hv⟩ := nonempty
    have lb := minimum_mass 2 f two ⟨v,(mem_supp (f:=f)).mp hv⟩
    norm_num [Word,Fintype.card_fun,F] at lb; omega
  obtain ⟨s,hs,ds⟩ := ex
  obtain ⟨e,hl,hr⟩ := chosen_split s ds
  let C := coefficient e A
  let L : Fin 3→Word 5→F := ![C {1,2},C {0,2},C {0,1}]
  let Q (i : Fin 3) := C {i}
  refine ⟨e,L,Q,C ∅,?_,?_,coefficient_degree e A d ∅,?_⟩
  · intro i; fin_cases i
    · exact coefficient_degree e A d {1,2}
    · exact coefficient_degree e A d {0,2}
    · exact coefficient_degree e A d {0,1}
  · intro i; simpa [Q,C] using coefficient_degree e A d {i}
  intro x y
  rw [eq,coefficient_sum]
  have all : (Finset.univ : Finset (Fin 3))={0,1,2} := by ext i; fin_cases i <;> simp
  have inds : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅,{0},{1},{2},{0,1},{0,2},{1,2},Finset.univ} := by
    rw [← Finset.powerset_univ,all]
    have base : ({2} : Finset (Fin 3)).powerset = {∅} ∪ {{2}} := by
      rw [← Finset.insert_empty (a:=(2:Fin 3)), Finset.powerset_insert, Finset.powerset_empty, Finset.image_singleton]
    simp only [Finset.powerset_insert,base,Finset.image_union,
      Finset.image_insert,Finset.image_singleton,Finset.insert_empty]
    ext I
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    clear * - I
    tauto
  have top := top_coefficient hs d ds e hl hr y
  rw [inds]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  rw [top]
  simp [raw,L,Q,C,mono_product,top,all,Finset.prod_insert] <;> ring

end Binary60.Low
