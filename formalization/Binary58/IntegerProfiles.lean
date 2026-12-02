import Mathlib.Tactic

/-! The last integer implication in Appendix A. All multiplicities count unordered
positive pairs. The product budget is at most 6, so these seven pair types suffice. -/
namespace Binary58

def PairData (D H t a₁ a₂ a₃ a₄ a₅ : ℤ) : Prop :=
  ∃ (D₀ : ℕ) (p₁₁ p₁₂ p₁₃ p₁₄ p₁₅ p₂₂ p₂₃ : ℕ),
    (D₀ : ℤ) ≤ D ∧
    (p₁₁ : ℤ) + 2*p₁₂ + 3*p₁₃ + 4*p₁₄ + 5*p₁₅ + 4*p₂₂ + 6*p₂₃ =
      6-t-2*D+4*D₀ ∧
    2*(p₁₁ : ℤ) + 6*p₁₂ + 12*p₁₃ + 20*p₁₄ + 30*p₁₅ + 16*p₂₂ + 30*p₂₃ =
      7*t^2-57*t+33+H-D+4*D₀ ∧
    (a₁ ≤ (if t=1 then 1 else 0) → p₁₁+p₁₂+p₁₃+p₁₄+p₁₅=0) ∧
    (a₂ ≤ (if t=2 then 1 else 0) → p₁₂+p₂₂+p₂₃=0) ∧
    (a₃ ≤ (if t=3 then 1 else 0) → p₁₃+p₂₃=0) ∧
    (a₄ ≤ (if t=4 then 1 else 0) → p₁₄=0) ∧
    (a₅ ≤ (if t=5 then 1 else 0) → p₁₅=0)

def LocalTests (D H a₁ a₂ a₃ a₄ a₅ : ℤ) : Prop :=
  (0 < a₂ → PairData D H 2 a₁ a₂ a₃ a₄ a₅) ∧
  (0 < a₃ → PairData D H 3 a₁ a₂ a₃ a₄ a₅) ∧
  (0 < a₄ → PairData D H 4 a₁ a₂ a₃ a₄ a₅) ∧
  (0 < a₅ → PairData D H 5 a₁ a₂ a₃ a₄ a₅)

private structure Totals (D H a₁ a₂ a₃ a₄ a₅ : ℤ) : Prop where
  pos : 0 ≤ H ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ 0 ≤ a₄ ∧ 0 ≤ a₅
  first : a₁+2*a₂+3*a₃+4*a₄+5*a₅=39
  second : a₁+4*a₂+9*a₃+16*a₄+25*a₅=75+4*D
  third : a₁+8*a₂+27*a₃+64*a₄+125*a₅=432+3*D-3*H

/-- Enumerate the six smaller multiplicities and compute the number of (1,1)
pairs by subtraction. The first equation bounds D₀ by 1, the product sum by 6. -/
private abbrev Small (D H t a₁ a₂ a₃ a₄ a₅ : ℤ) : Prop :=
  ∃ b : Fin 2, ∃ j : Fin 4, ∃ k : Fin 3, ∃ l m n p : Fin 2,
    let D₀ : ℤ := b.val
    let v : ℤ := j.val
    let w : ℤ := k.val
    let y : ℤ := l.val
    let z : ℤ := m.val
    let r : ℤ := n.val
    let s : ℤ := p.val
    let u := 6-t-2*D+4*D₀ - (2*v+3*w+4*y+5*z+4*r+6*s)
    D₀ ≤ D ∧ 0 ≤ u ∧
    2*u+6*v+12*w+20*y+30*z+16*r+30*s=7*t^2-57*t+33+H-D+4*D₀ ∧
    (a₁ ≤ (if t=1 then 1 else 0) → u+v+w+y+z=0) ∧
    (a₂ ≤ (if t=2 then 1 else 0) → v+r+s=0) ∧
    (a₃ ≤ (if t=3 then 1 else 0) → w+s=0) ∧
    (a₄ ≤ (if t=4 then 1 else 0) → y=0) ∧
    (a₅ ≤ (if t=5 then 1 else 0) → z=0)

private theorem small_of_pair {D H t a₁ a₂ a₃ a₄ a₅ : ℤ} (hd : D≤1) (ht : 2≤t)
    (h : PairData D H t a₁ a₂ a₃ a₄ a₅) : Small D H t a₁ a₂ a₃ a₄ a₅ := by
  obtain ⟨b,u,v,w,y,z,r,s,bd,pr,cu,h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨⟨b,by omega⟩,⟨v,by omega⟩,⟨w,by omega⟩,⟨y,by omega⟩,⟨z,by omega⟩,
    ⟨r,by omega⟩,⟨s,by omega⟩,?_⟩
  dsimp only
  have eq : 6-t-2*D+4*b-(2*v+3*w+4*y+5*z+4*r+6*s : ℤ)=(u:ℤ) := by omega
  rw [eq]
  exact ⟨bd,by positivity,cu,fun a => by exact_mod_cast h₁ a,
    fun a => by exact_mod_cast h₂ a,fun a => by exact_mod_cast h₃ a,
    fun a => by exact_mod_cast h₄ a,fun a => by exact_mod_cast h₅ a⟩

structure Profile where
  d : ℤ
  h : ℤ
  a₁ : ℤ
  a₂ : ℤ
  a₃ : ℤ
  a₄ : ℤ
  a₅ : ℤ
deriving DecidableEq

/-- The remaining multiplicities are determined by the first two moments.
Divisibility of the third-moment difference is tested separately. -/
def profile (d i j k : ℤ) : Profile :=
  let b := 18+2*d-3*i-6*j-10*k
  let a := 39-2*b-3*i-4*j-5*k
  ⟨d,(432+3*d-(a+8*b+27*i+64*j+125*k))/3,a,b,i,j,k⟩

private def admissible (p : Profile) : Bool := decide (
  0 ≤ p.a₁ ∧ 0 ≤ p.a₂ ∧ 0 ≤ p.h ∧
  p.a₁+8*p.a₂+27*p.a₃+64*p.a₄+125*p.a₅=432+3*p.d-3*p.h)

private instance (D H t a₁ a₂ a₃ a₄ a₅ : ℤ) :
    Decidable (Small D H t a₁ a₂ a₃ a₄ a₅) := by
  unfold Small
  dsimp only
  iterate 7 refine @Nat.decidableExistsFin _ _ (fun _ => ?_)
  infer_instance

private def localOK (p : Profile) : Bool :=
  let test (t count : ℤ) := decide (0<count → Small p.d p.h t p.a₁ p.a₂ p.a₃ p.a₄ p.a₅)
  test 2 p.a₂ && test 3 p.a₃ && test 4 p.a₄ && test 5 p.a₅

/-- Explicit finite ranges implied by the second moment and nonnegativity. -/
def profiles (d : ℤ) : List Profile := do
  let i ← List.range 9
  let j ← List.range 5
  let k ← List.range 4
  let p := profile d i j k
  if admissible p then [p] else []

theorem globalCounts : (profiles 0).length=20 ∧ (profiles 1).length=22 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem noLocalSurvivors :
    (profiles 0).filter localOK = [] ∧ (profiles 1).filter localOK = [] := by decide

private theorem covered {D H a₁ a₂ a₃ a₄ a₅ : ℤ} (hd : D=0 ∨ D=1)
    (h : Totals D H a₁ a₂ a₃ a₄ a₅) :
    (⟨D,H,a₁,a₂,a₃,a₄,a₅⟩ : Profile) ∈ profiles D := by
  obtain ⟨⟨hH,h₁,h₂,h₃,h₄,h₅⟩,f,s,c⟩ := h
  let p : Profile := ⟨D,H,a₁,a₂,a₃,a₄,a₅⟩
  have eq : profile D a₃.toNat a₄.toNat a₅.toNat = p := by
    have eb : 18+2*D-3*a₃-6*a₄-10*a₅=a₂ := by omega
    have ea : 39-2*a₂-3*a₃-4*a₄-5*a₅=a₁ := by omega
    have eh : (432+3*D-(a₁+8*a₂+27*a₃+64*a₄+125*a₅))/3=H := by omega
    rw [Int.toNat_of_nonneg h₃,Int.toNat_of_nonneg h₄,Int.toNat_of_nonneg h₅]
    unfold profile
    dsimp only
    rw [eb,ea,eh]
  have ap : admissible p = true := by simp [admissible,p]; omega
  change p ∈ _
  simp only [profiles,List.bind_eq_flatMap,List.mem_flatMap,List.mem_range]
  refine ⟨a₃.toNat,by omega,a₄.toNat,by omega,a₅.toNat,by omega,?_⟩
  rw [eq,if_pos ap]
  exact List.mem_singleton_self _

theorem noIntegerProfile {D H a₁ a₂ a₃ a₄ a₅ : ℤ} (hD : D=0 ∨ D=1)
    (hp : 0 ≤ H ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ 0 ≤ a₄ ∧ 0 ≤ a₅)
    (f : a₁+2*a₂+3*a₃+4*a₄+5*a₅=39)
    (s : a₁+4*a₂+9*a₃+16*a₄+25*a₅=75+4*D)
    (c : a₁+8*a₂+27*a₃+64*a₄+125*a₅=432+3*D-3*H)
    (hl : LocalTests D H a₁ a₂ a₃ a₄ a₅) : False := by
  let p : Profile := ⟨D,H,a₁,a₂,a₃,a₄,a₅⟩
  have mem := covered hD (show Totals D H a₁ a₂ a₃ a₄ a₅ from ⟨hp,f,s,c⟩)
  have hle : D≤1 := by omega
  have ok : localOK p = true := by
    simp only [localOK,p,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨fun a => small_of_pair hle (by decide) (hl.1 a),
      fun a => small_of_pair hle (by decide) (hl.2.1 a)⟩,
      fun a => small_of_pair hle (by decide) (hl.2.2.1 a)⟩,
      fun a => small_of_pair hle (by decide) (hl.2.2.2 a)⟩
  have hit : p ∈ (profiles D).filter localOK := List.mem_filter.mpr ⟨mem,ok⟩
  have none : (profiles D).filter localOK=[] := hD.elim
    (fun h => h ▸ noLocalSurvivors.1) (fun h => h ▸ noLocalSurvivors.2)
  simp [none] at hit
end Binary58
