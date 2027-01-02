import NR53.OrientFlip

/-! The split of original pairs in the ordinary input places each real first leg before the row threshold exactly when selected. -/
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

open Ordinary

theorem ordinary {t : Ordinary.State F} {u v : Mem ℤ} (b : Valid t) :
    Oriented (t.1.decode t.2.1) (addresses (Ordinary.post t u v) (pairTips t))
      (install (Ordinary.post t u v)) := by
  obtain ⟨o⟩ := b.order
  intro i
  let a := roster t
  change tab false (Ordinary.count a) (fun j => decide (j < rowCount a)) (pairTips t i.val) = true ↔ _
  rw [o.pair_tip,tab_in _ _ (o.place _).isLt,decide_eq_true_iff]
  by_cases g : i ∈ t.1.decode t.2.1
  · exact iff_of_true (o.row_loc (.inl (⟨i,g⟩,false))).1 g
  exact iff_of_false (not_lt.mpr (o.col_loc i g false).1) g

theorem initial {t : Launch.Task F} {c : Fin t.1.pairs → ℤ} (b : Launch.Starts t c) :
    Oriented (Launch.current t (Launch.prepare t)).chosen (fieldAt t).2.2 (fieldAt t).2.1 :=
  ordinary (u:=(Legs.beginTable (Launch.data t)).2.1)
    (v:=(Legs.beginTable (Launch.data t)).2.2) b.basis

end NR53.Branched.Restart
