import NR15.Return.Meter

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

open NR53.Contacts.Remap

theorem block_bound {v : Mem ℕ} {D : Table} (a : Runs.Blocks k v D) : D.1 ≤ k := by
  have h (i : ℕ) (l : i ≤ D.1) : i ≤ Postorder.Split.cut D i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (a.step i l))
  exact (h D.1 le_rfl).trans_eq a.last

def length (v : Restart.Labeled F) := v.1.1.rows+v.2.1.1+1
structure Bound (t : Stage F) (u : Data F) : Prop where
  fit : Fit (label t u)
  quick : linear (order t u).1 ≤ (span t:ℝ)
  levels : u.1.2.2.2.1.1 ≤ span t
  width : (copy (order t u)).1.width ≤ span t
  roll : (copy (order t u)).1.count ≤ span t
  localLen : length (label t u) ≤ 3*span t
  price : length (label t u) ≤ 300*Mid.logs t^3*Digit.Late.major (radius t)

variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

theorem bounds : Bound t u := by
  have s₀ : S₀.card ≤ t.rows := by simpa using card_le_univ S₀
  have h := v.width
  have p : 1 ≤ span t := Mid.span_pos _
  have l : (copy (order t u)).1.count ≤ span t := by
    apply v.concise.trans
    unfold Tier.Study.span at *
    omega
  have z := (block_bound v.divided).trans l
  have q := v.rows
  refine ⟨v.fit,?_,z,v.cols.trans ?_,l,?_,?_⟩
  · unfold linear
    change (u.1.2.2.1.width:ℝ) + t.pairs + t.rows + 1 ≤ (span t:ℝ)
    rw [v.shelf.width]
    norm_cast
    unfold Tier.Study.span at *
    omega
  · unfold Tier.Study.span; omega
  · change (copy (order t u)).1.rows + u.1.2.2.2.1.1 + 1 ≤ _
    unfold Tier.Study.span at *
    omega
  · have o := (Tier.Study.radius_bound t).1
    have m₀ : logFactor (span t) ≤ Mid.logs t :=
      logFactor_mono ((Nat.le_mul_of_pos_left _ (show 0 < 200 by decide)).trans (Nat.le_add_right _ _))
    have w := v.levels.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 20000 o)
      (Nat.pow_le_pow_left m₀ 3))
    have y := Nat.mul_le_mul_right (radius t * radius t) (pow_pos (Mid.logs_pos t) 3)
    have x := Nat.mul_pos (Mid.radius_pos t) (Mid.radius_pos t)
    change (copy (order t u)).1.rows + u.1.2.2.2.1.1 + 1 ≤ _
    unfold Digit.Late.major
    nlinarith only [q,o,w,y,x]
end Base

end NR15.Port
