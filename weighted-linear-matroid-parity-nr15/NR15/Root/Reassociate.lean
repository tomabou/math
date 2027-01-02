import NR15.Root.Footprint

/-! Reassociation of the old and new pivots, in both directions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR53.Skew NR53.Wedge Finset Matrix Binary
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {i : J} {k : I} {X : Finset J} {Z : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}

variable {U : Finset I}

theorem split_axis (a : ∀ i, Y i) (p : Axis I Y → Prop)
    (u : ∀ k, p (unit Y k)) (h : ∀ i, p (hub I Y i))
    (t : ∀ c i, p (tip I c i)) (d : ∀ c i, p (plug I c i)) : ∀ x, p x := by
  rintro (((k|j)|⟨i,y⟩)|⟨i,y⟩)
  · exact u k
  · exact h j
  · simpa only [tip,Function.update_self] using t (Function.update a i y) i
  simpa only [plug,Function.update_self] using d (Function.update a i y) i

def removed (I : Type) [DecidableEq I] (a : ∀ i, Y i) (X : Finset J) :=
  X.biUnion (fun i => {plug I a i,tip I a i})

@[simp] theorem rem_unit : unit Y k ∉ removed I a X := by
  simp [removed,unit,plug,tip]

@[simp] theorem rem_hub : hub I Y i ∉ removed I a X := by
  simp [removed,hub,plug,tip]

@[simp] theorem rem_tip : tip I c i ∈ removed I a X ↔ i ∈ X ∧ c i = a i := by
  simp only [removed,mem_biUnion,mem_insert,mem_singleton,tip_eq]
  simp [tip,plug]

@[simp] theorem rem_plug : plug I c i ∈ removed I a X ↔ i ∈ X ∧ c i = a i := by
  simp only [removed,mem_biUnion,mem_insert,mem_singleton,plug_eq]
  simp [tip,plug]

theorem disjoint (su : Disjoint U Z) :
    Disjoint (used o a U) (next o a b Z) := by
  rw [disjoint_left]
  apply split_axis a (fun x => x ∈ used o a U → x ∉ next o a b Z)
  · simpa [used] using disjoint_left.mp su
  · simp [used]; grind
  · simp [used]; grind
  · simp [used]

theorem footprint (mon : ∀ i, o i ≠ a i → o i ≠ b i) :
    used o a U ∪ next o a b Z =
      removed I a (changes o a ∩ changes a b) ∪ used o b (U ∪ Z) := by
  ext x
  revert x
  apply split_axis a
  · simp [used]
  · simp [used]; grind
  · simp [used]; grind
  · simp [used]; grind

end NR15.Root.Board
