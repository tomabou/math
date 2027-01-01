import FastLDMI.Audit.Field.Lengths

/-! Optional precomputation of widths for the scalar-offset representation of sum indices. -/

namespace FastLDMI.AxisInventory
open LDMI Audit.FieldCheck

variable {K W A B I J : Type} {o : Ops K W} {f : A → B} {D : Dimensions}

/-- Headers in the original dimensions, already shifted for the extra
point in either private range. Each slot consists of four scalar words. -/
def row : Fin 16 → Header := ![
  ⟨1,0,0,0⟩, ⟨0,1,0,1⟩, ⟨0,0,1,1⟩,
  ⟨1,1,0,1⟩, ⟨1,0,1,1⟩, ⟨2,1,0,1⟩, ⟨2,0,1,1⟩,
  ⟨4,1,1,2⟩, ⟨0,1,1,2⟩, ⟨0,1,1,3⟩, ⟨4,2,2,5⟩,
  ⟨12,12,12,25⟩, ⟨24,24,24,50⟩, ⟨48,48,48,100⟩,
  ⟨52,50,50,105⟩, ⟨104,100,100,210⟩]

/-- Four literal loads and nine operations on scalar indices. -/
def evaluate (D : Dimensions) (i : Fin 16) : MM.Result ℕ :=
  let x := (row i).evaluate D
  ⟨x.value, 4 + x.trace.length⟩

/-- No traversal of a dimension-dependent input or an equivalence. -/
def prepare (D : Dimensions) : MM.Result (Fin 16 → ℕ) :=
  MM.tabulate (.given 16) (evaluate D)

theorem prepare_eq (D : Dimensions) :
    prepare D = ⟨fun i => ((row i).evaluate D).value, 259⟩ :=
  MM.tabulate_uniform (.given 16) (fun i => ((row i).evaluate D).value) 13

theorem preparation_cost (D : Dimensions) : (prepare D).cost = 259 := by
  rw [prepare_eq]

/-- The left width is available in the indicated scalar slot, independently
of the coefficients used to present an axis with this index type. -/
def Stored (D : Dimensions) (I : Type) : Prop :=
  ∃ i, ∀ a : Axis I, a.size = (prepare D).value i

theorem stored [Fintype I] (i : Fin 16)
    (h : Fintype.card I = ((row i).evaluate D).value) : Stored D I := by
  refine ⟨i, fun a => ?_⟩
  rw [prepare_eq, ← a.length_size]
  exact a.length_eq.trans h

end FastLDMI.AxisInventory
