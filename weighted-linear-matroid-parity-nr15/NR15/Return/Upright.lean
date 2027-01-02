import NR15.Return.Reclaim

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

theorem upright : Chart.Sides X.chosen (convert (reclaim t u)) := by
  obtain ⟨m,η,i,p₀,_⟩ := v.place
  intro j
  let f := copy (order t u)
  let k := (layout η).leg (j,false)
  have l : k.val < f.1.width := k.isLt.trans_eq p₀.assigned.size.symm
  change tab false f.1.width (fun a => decide (a < f.1.rows)) (f.2.1.1 j.val) = true ↔ _
  rw [p₀.names.tip j,tab_in _ _ l,decide_eq_true_eq]
  change k.val < f.1.1.1.2 ↔ _
  rw [p₀.assigned.row k]
  change u.1.2.2.1.board.2.1 (i ((layout η).leg (j,false))).val = true ↔ _
  rw [p₀.maps.pair,v.shelf.values.color]
  exact v.orient j

theorem pile : Digit.Sums (finish t u) :=
  Rounds.summed_after (reclaim t u)

end Base

end NR15.Port
