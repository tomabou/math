import NR15.Below.Shift

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Below



open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}



theorem old_limit (f : NR53.Feasible A w L J S) (u : Root.NoNeutral A w L J S)
    (v : BaseForm A J S a M) (d : Aligned a α) (r : Rates a J w L π)
    (j : Tight A w L J S K T)
    (e : Kept κ.Known b 0 α π q s P B)
    (h : κ.count = α.nodes) (o : ∀ i, s i % 2 = 1)
    (w₀ : Blank α H) (l : Legal q s H)
    (m : Spin.physical (forestForm H B) = M)
    (z : ∀ i ∈ a.cuts T, q i = π i) :
    ∃ X, X.Perm (a.order (J ∆ K)) ∧ Height.Limited κ α X (16*((J ∆ K).card:ℤ)+8) := by
  have t := e.clean.built
  obtain ⟨X,g,y⟩ := Labels.ordered d t (J ∆ K)
  have q₀ : Height.Witness α M (tilt π) X (a.cuts T) := by
    refine ⟨fun Y k c => nonneg f u v d t r k c,?_,fun Y k c => minimal f v d t r j y k c⟩
    exact (Labels.physical v j.sub y).mpr (by rw [symmDiff_symmDiff_cancel_left];exact j.basis)
  refine ⟨X,y,Height.certificate e h ?_⟩
  intro cut b
  have m₀ := Height.physical_count e o g b w₀ l m q₀ (d.separate T) (a.even v.basis j.basis j.sub)
  have eq : weight q (a.cuts T) = weight π (a.cuts T) := Rule.reweight _ _ _ z
  have p₀ := j.exactCost
  rw [slack_formula j.sub] at p₀
  rw [Labels.cost r y,symmDiff_symmDiff_cancel_left,eq,r.singles,Height.excess,y.length_eq,Labels.size] at m₀
  omega


end NR15.Below
