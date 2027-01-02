import NR53.RestartPlan

/-! No ordering of the two columns of a real pair is required by a restored dictionary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {a : ↥S} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {X Y : List (Fin n)} {V : Selection p}

def eitherWay (τ : Reprice.Task (Ordinary.Name p S) n) (i j : Fin n) :=
  realPair τ i j ∨ realPair τ j i

theorem cycles_both (a : α.Pairs (eitherWay τ)) (V : Selection p) :
    α.Closed ((layout τ).order V) := by
  induction α with
  | void => trivial
  | pair j i =>
    rcases (show eitherWay τ j i from a) with ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩ <;>
      rw [Spin.Structure.Closed,from_leg,from_leg] <;> simp
  | merge _ _ v y => exact ⟨v a.1,y a.2⟩
  | stretchBy _ _ e => exact e a

theorem picked_both (a : α.Pairs (eitherWay τ)) (x : Spin.Pick α X) :
    ∃ V, ∀ i, i ∈ X ↔ i ∈ (layout τ).order V := by
  induction x with
  | void | empty => exact ⟨∅,fun _ => by rw [from_leg];simp⟩
  | @full j i =>
    rcases (show eitherWay τ j i from a) with u|u
    · exact chosen (τ:=τ) (α:=.pair j i) u .full
    obtain ⟨V,h⟩ := chosen (τ:=τ) (α:=.pair i j) u .full
    exact ⟨V,fun k => by rw [← h]; simp [or_comm]⟩
  | both _ _ u v =>
    obtain ⟨P,k⟩ := u a.1
    obtain ⟨Q,y⟩ := v a.2
    refine ⟨P ∪ Q,fun i => ?_⟩
    rw [List.mem_append,k i,y i,from_leg,from_leg,from_leg]
    simp only [mem_union]
    grind
  | high _ h => exact h a

end NR53.Branched.Restart
