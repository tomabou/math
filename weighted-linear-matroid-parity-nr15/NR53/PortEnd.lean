import NR53.OldGates

/-! At the end of the prescribed price interval a single ordinary graph represents all choices of remaining singletons, including unmerged old parts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H}
  {x x' : Cabinet F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {f : Fin n → Prop} {m : Fin n → Fin n} {Z : Finset (Fin n)}

namespace Portals
variable (b : Portals R x P f m) (w : Look R x P)
include b

theorem graph : EndGraph (startHubs R x.1.1) (litData x.1.1) f m := by
  refine ⟨b.stack.root.lit,⟨?_,?_,?_⟩,b.head,fun i => b.trimmed_single⟩
  · intro i h j
    change (trimmed D x.1.1.1.2).B i j = 0
    rw [trim_at,b.gates.silent i h j,ite_self]
  · change ∀ i, f i → eqRow D x.1.1 i = 1
    rw [b.row]; exact b.gates.onGate
  · change ∀ i, ¬f i → eqRow D x.1.1 i = 0
    rw [b.row]; exact b.gates.offGate

theorem reached (e : x.1.1.2.2.1 = 0) (Z : Finset (Fin n)) :
    enables R x.1.1 P f Z ↔ acceptsSet (startHubs R x.1.1) f Z := by
  have r : Skew.Hubs.Shape (startHubs R x.1.1) (evalAt n x.1.1.1.2) (paint n x.1.1) P :=
    ⟨(b.stack.saved.shape paint_odd).real,(b.stack.saved.shape paint_odd).place⟩
  have v : owed x.1.1 Z = -(∑ i ∈ Z, evalAt n x.1.1.1.2 i) := by simp [owed,e]
  rw [enables,v]
  exact zero_grade (S := others (startHubs R x.1.1) f) r b.stack.root.priced

theorem away : working R (protectedAxes f m) = others R f := by
  ext k
  change (∀ i ∈ protectedAxes f m, R.ofAxis i ≠ k) ↔ ¬f (R.hub k)
  constructor
  · exact fun h q => h _ ⟨R.hub k,q,Or.inl rfl⟩ (R.own k)
  · intro q i a e
    rcases a with ⟨j,h,rfl|rfl⟩
    · exact q (by rwa [← e,b.head _ h])
    · exact q (by rwa [← e,(b.single j h).mate.1,b.head _ h])

end Portals

end NR53.Front
