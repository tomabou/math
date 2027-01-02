import NR15.Return.Place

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

theorem borders {a₀ : Addresses} (p₀ : Assign a₀ a s) :
    a₀.1.2 ≤ Fintype.card {i : Fin n // s i = true} := by
  have h := p₀.bound
  let r : Fin a₀.1.2 → Fin m := Fin.castLE h
  let f : Fin a₀.1.2 → {i : Fin n // s i = true} :=
    fun i => ⟨a (r i),(p₀.row _).mp i.isLt⟩
  have j : Function.Injective f := by
    intro i l w
    have d : r i = r l := a.injective (congrArg Subtype.val w)
    exact Fin.ext (congrArg (@Fin.val m) d)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f j


variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

theorem rows : (copy (order t u)).1.rows ≤ 2*t.rows := by
  obtain ⟨_,_,_,p₀,_⟩ := v.place
  have h : leafBits n (copy (order t u)).1.2.1 = s := funext v.shelf.values.color
  exact (borders (h ▸ p₀.assigned : Assign _ _ s)).trans v.height

theorem cols : (copy (order t u)).1.width ≤ 2*(t.pairs+t.rows) := by
  obtain ⟨m,_,i,p₀,_⟩ := v.place
  have h : m ≤ n := by simpa using Fintype.card_le_of_injective _ i.injective
  have a₀ : S₀.card ≤ t.rows := by simpa using card_le_univ S₀
  exact p₀.assigned.size.trans_le (h.trans (v.width.trans_le
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left a₀ _))))

end Base

end NR15.Port
