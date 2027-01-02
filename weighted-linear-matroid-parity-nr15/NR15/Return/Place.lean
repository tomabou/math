import NR15.Port.Ports
import NR53.RestartSubset
import NR53.RestartRange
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

def order (t : Stage F) (u : Data F) : Restart.Request F :=
  (((u.1.2.2.1.width,t.pairs,t.rows),u.1.1,u.1.1.2.1,u.2.1.2),u.1.2.2.1.1)

variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

theorem location : Locates (order t u).1 ((layout e).restrict v.seats.sub) (injectName e v.seats.sub) := by
  refine ⟨v.shelf.width,rfl,rfl,v.addr.restrict _,?_,fun _ _ => rfl,fun _ => rfl,?_⟩
  · rw [← v.snapshot]
    exact fun _ => Substitute.Pool.chosen_iff.symm
  · intro j
    let k : ↥S₀ := ⟨j.val,v.seats.sub j.property⟩
    change u.1.1.2.1 (Units e k).val = (gate e k).val
    rw [v.labels,unit_label]

theorem place :
    ∃ (m : ℕ) (η : Reprice.Task (Ordinary.Name t.pairs X.live) m) (i : Fin m ↪ Fin n),
      Placed η ((layout e).restrict v.seats.sub) i (copy (order t u)).1 (copy (order t u)).2.1 (copy (order t u)).2.2 ∧
      ∀ j, η.toll (.inl j) = pairFee X.chosen (markedCost t.charge X.marks) j := by
  apply Locates.place (d:=(order t u)) v.location
  · intro j
    exact (v.shelf.values.color _).trans
      ((v.seats.color ⟨j.val,v.seats.sub j.property⟩).mpr j.property)
  · exact ⟨false,fun j => (v.shelf.values.color _).trans
      (v.seats.blank ⟨j.val,v.seats.sub j.property⟩)⟩

end Base

end NR15.Port
