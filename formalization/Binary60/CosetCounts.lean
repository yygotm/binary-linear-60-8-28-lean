import Mathlib.Tactic
namespace Binary60
namespace CosetCounts

/-- Table (9) records (intersection size, number of active outside coefficients). -/
def side (i : Fin 4) : ℤ × ℤ := ![(1,2),(3,0),(0,1),(1,0)] i

def spectra : Finset (ℤ × ℤ) :=
  {(3,2),(3,4),(3,6),(3,8),(4,5),(4,7),(5,4),(5,6),(5,8),(6,7),(7,6),(7,8)}

private theorem spectrum_table : ∀ a b c : Fin 4, ∀ j Y : Fin 4,
    let x := side a
    let y := side b
    let z := side c
    let I := x.1+y.1+z.1-2*(j.val:ℤ)
    let F := 8-x.2-y.2-z.2+2*(Y.val:ℤ)
    (j.val:ℤ) ≤ min x.1 (min y.1 z.1) → (Y.val:ℤ) ≤ min x.2 (min y.2 z.2) →
    3 ≤ I → I ≤ 7 → 0 ≤ F → F ≤ 8 → (I,F) ∈ spectra := by decide

theorem spectrum_covered (a b c : Fin 4) (j Y : ℕ)
    (hj : (j:ℤ) ≤ min (side a).1 (min (side b).1 (side c).1))
    (hy : (Y:ℤ) ≤ min (side a).2 (min (side b).2 (side c).2))
    {I F : ℤ} (hu : I=(side a).1+(side b).1+(side c).1-2*j)
    (hf : F=8-(side a).2-(side b).2-(side c).2+2*Y)
    (hi : 3≤I ∧ I≤7) (hF : 0≤F ∧ F≤8) : (I,F) ∈ spectra := by
  have cap : ∀ i : Fin 4, (side i).1≤3 ∧ (side i).2≤2 := by decide
  have := cap a
  subst I; subst F
  exact spectrum_table a b c ⟨j,by omega⟩ ⟨Y,by omega⟩ hj hy hi.1 hi.2 hF.1 hF.2

structure Row where
  N : ℤ
  odd : ℤ
  threes : ℤ
  fours : ℤ
  active : ℤ
  deriving DecidableEq

def table : List Row :=
  [⟨0,6,4,0,6⟩,⟨0,6,4,1,8⟩,⟨0,6,6,0,8⟩,
   ⟨2,6,3,0,4⟩,⟨2,6,3,1,6⟩,⟨2,6,5,0,6⟩,⟨2,10,4,0,4⟩,
   ⟨3,8,3,1,5⟩,⟨3,8,5,0,5⟩,
   ⟨4,6,4,0,4⟩,⟨4,6,4,1,6⟩,⟨4,6,6,0,6⟩,⟨4,10,3,0,2⟩]

private def specList : List (ℤ × ℤ) := [(3,2),(3,4),(3,6),(3,8),(4,5),(4,7),(5,4),(5,6),(5,8),(6,7),(7,6),(7,8)]

set_option maxRecDepth 8192 in
private theorem check_rows : ∀ v ∈ specList, ∀ o : Fin 15, ∀ t : Fin 7, ∀ f : Fin 2,
    let a : ℤ := o.val
    let b : ℤ := t.val
    let c : ℤ := f.val
    let s := 18-a-2*b-4*c
    (a=2 ∨ a=6 ∨ a=8 ∨ a=10 ∨ a=14) → 3≤b → b≤a → 0≤s → s≤2*(16-a-c) →
    2*v.1-4*v.2=a-4*b-8*c → (⟨7-v.1,a,b,c,v.2⟩ : Row) ∈ table := by decide

/-- Project the scalar and Parseval conditions to exactly the rows of §6. -/
theorem table_covered {I F o n₃ n₄ n₂ : ℤ} (spec : (I,F) ∈ spectra)
    (odd : o=2 ∨ o=6 ∨ o=8 ∨ o=10 ∨ o=14)
    (h3 : 3≤n₃ ∧ n₃≤o) (h4 : n₄=0 ∨ n₄=1)
    (h2 : 0≤n₂ ∧ n₂≤16-o-n₄) (total : 2*n₂=18-o-2*n₃-4*n₄)
    (par : 2*I-4*F=o-4*n₃-8*n₄) : (⟨7-I,o,n₃,n₄,F⟩ : Row) ∈ table := by
  have hv : (I,F)∈ specList := by
    simpa only [spectra,specList,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using spec
  let a : Fin 15 := ⟨o.toNat,by omega⟩
  let b : Fin 7 := ⟨n₃.toNat,by omega⟩
  let c : Fin 2 := ⟨n₄.toNat,by omega⟩
  have ha : (a.val:ℤ)=o := by dsimp [a]; omega
  have hb : (b.val:ℤ)=n₃ := by dsimp [b]; omega
  have hc : (c.val:ℤ)=n₄ := by dsimp [c]; omega
  have hit := check_rows (I,F) hv a b c
  dsimp only at hit
  rw [ha,hb,hc] at hit
  exact hit odd h3.1 h3.2 (by omega) (by omega) par

theorem survivors (r : Row) (hr : r ∈ table)
    (cap0 : r.N=0 → r.threes≤1) (cap2 : r.N=2 → r.threes≤2)
    (cap3 : r.N=3 → r.threes≤4) (cap4 : r.N=4 → r.threes≤3 ∧ r.odd≠10) :
    r.threes=3 ∧ r.fours=1 := by
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> norm_num at *
end CosetCounts
end Binary60
