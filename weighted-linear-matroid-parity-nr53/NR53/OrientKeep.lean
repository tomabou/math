import NR53.OrientFlip

/-! Sorting a projected palette gives the stored bit for the original pair through the inverse array. -/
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
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}

theorem Locates.side {X : Request F} {a : Layout p S n}
    {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
    (b : Locates X.1 a f₀) (o : Oriented J X.1.loc X.2.1) :
    Oriented J (convert (refresh X)).2.2 (convert (refresh X)).2.1 := by
  let w := X.2.1.1.2.1
  obtain ⟨e,g,u⟩ := b.inside w
  intro i
  obtain ⟨j,t⟩ := (show f₀ (.inl i,false) ∈ Set.range e by rw [u];exact ⟨_,rfl⟩)
  have v : X.1.loc.1 i.val = (e j).val := by rw [b.loc.tip,t,b.label]
  have z : (X.1.output w).1 i.val = j.val := by
    change tab 0 X.1.pairs (fun l => X.1.rename w (X.1.loc.1 l)) i.val = _
    rw [b.pairs,tab_in _ _ i.isLt,v]
    exact g.pos _
  change tab false (X.1.width w) (fun l => decide (l < (X.1.ids w).1.2))
    ((X.1.output w).1 i.val) = true ↔ _
  rw [z,tab_in _ _ j.isLt,decide_eq_true_iff,g.row]
  have r := o i
  rw [v] at r
  exact r

end NR53.Branched.Restart
