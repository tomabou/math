import NR53.PinGroup

/-! For a full component, its only old nonbinary child with all the rows keeps its previous pivot or changes from a row pivot to a column pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
variable {a₀ : g.Heads} {γ : Fin n → Bool} {m : ℕ}

theorem Sticky.retain (s : Sticky g m)
    (u : Slim R γ) (ind : ∀ i, γ i = true ↔ i.val < m)
    (mat : Graded D.B γ Bool.not) (src : ∃ b, MonoRow γ b D.c) (v : R.NoInside D.B)
    (t : E.full (R.ofAxis a₀.val)) (l : E.together (R.ofAxis a₀.val) k) (b : R.Broad k)
    (old : ∀ i, E.together (R.ofAxis a₀.val) (R.ofAxis i) → γ i = true → R.ofAxis i = k) :
    a₀.val = R.hub k ∨ (γ (R.hub k) = true ∧ γ a₀.val = false) := by
  obtain ⟨j,h,r⟩ := b.has_mark u
  obtain ⟨p,c⟩ := src
  have d := (E.same l).mp t
  have pref := s k d ⟨j,h,(ind _).mp r⟩ 
    (fun i w e => old i (E.eqv.trans l w) ((ind _).mpr e))
  have y := g.reuse mat c d b v (fun i e n =>
    Bool.eq_false_iff.mpr (fun q => n (old i (E.eqv.trans l e) q))) pref
  rw [← g.group.mpr l,Guide.at_head t] at y
  exact y

end NR53.Front
