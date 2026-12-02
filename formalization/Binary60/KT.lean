import Binary60.Inputs
namespace Binary60
open BinaryBasics CodeArithmetic
open scoped BigOperators

def exampleCubic (x : Word 6) : F := x 0 * x 1 * x 2

theorem exampleDegree : degreeLE 3 exampleCubic := by
  intro a b c d x
  simp only [diff,exampleCubic,Pi.add_apply]
  ring

set_option maxRecDepth 8192 in
theorem exampleMass : mass exampleCubic = 8 := by decide

/-- Both the antecedent and the claimed classification have a common witness. -/
theorem kt_example :
    ∃ f : Word 6 → F, degreeLE 3 f ∧ 0 < mass f ∧ mass f < 2^(6-2) ∧
      ∃ e : Word 6 ≃ᵃ[F] Word 6, ∀ x, f x = pairedForm 1 (by decide) (e x) := by
  refine ⟨exampleCubic,exampleDegree,by rw [exampleMass]; decide,by rw [exampleMass]; decide,
    AffineEquiv.refl F _,?_⟩
  intro x
  simp [exampleCubic,pairedForm,mul_assoc]
theorem mass_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (g : β → F) {f : α → F} (h : ∀ x,f x=g (e x)) : mass f=mass g := by
  unfold mass; simp_rw [h]; exact e.sum_comp (fun y => (g y).val)

set_option maxRecDepth 16384 in
private theorem pair6 : ∀ μ : Fin 3, ∀ (_ : 1 ≤ μ.val) (h : 2*μ.val+1 ≤ 6),
    mass (pairedForm μ.val h) ∈ ({8,12,14} : Finset ℕ) := by decide

set_option maxRecDepth 16384 in
private theorem pair8 : ∀ μ : Fin 4, ∀ (_ : 1 ≤ μ.val) (h : 2*μ.val+1 ≤ 8),
    mass (pairedForm μ.val h) ∈ ({32,48,56} : Finset ℕ) := by decide

set_option maxRecDepth 16384 in
theorem kt_weights6 (kt : KT) (f : Word 6 → F) (d : degreeLE 3 f)
    (pos : 0 < mass f) (h : mass f < 16) : mass f ∈ ({8,12,14} : Finset ℕ) := by
  obtain ⟨e,hf|hf⟩ := kt 6 (Or.inl rfl) f d pos h
  · obtain ⟨μ,lo,sz,he⟩ := hf
    rw [mass_equiv e.toEquiv _ he]; exact pair6 ⟨μ,by omega⟩ lo sz
  · obtain ⟨sz,he⟩ := hf
    rw [mass_equiv e.toEquiv _ he]
    exact (by decide : mass (twoCubics (m:=6) (by decide)) ∈ ({8,12,14} : Finset ℕ))

set_option maxRecDepth 16384 in
theorem kt_weights8 (kt : KT) (f : Word 8 → F) (d : degreeLE 3 f)
    (pos : 0 < mass f) (h : mass f < 64) : mass f ∈ ({32,48,56} : Finset ℕ) := by
  obtain ⟨e,hf|hf⟩ := kt 8 (Or.inr rfl) f d pos h
  · obtain ⟨μ,lo,sz,he⟩ := hf
    rw [mass_equiv e.toEquiv _ he]; exact pair8 ⟨μ,by omega⟩ lo sz
  · obtain ⟨sz,he⟩ := hf
    rw [mass_equiv e.toEquiv _ he]
    exact (by decide : mass (twoCubics (m:=8) (by decide)) ∈ ({32,48,56} : Finset ℕ))
end Binary60
