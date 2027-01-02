import NR15.Return.Upright
import NR15.Return.Borders
import NR15.Return.Count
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

open NR53.Front.Archive

variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

theorem incumbent (g : Chart.Recorded t.array.matrix X.chosen ((layout e).restrict v.seats.sub) u.1.2.2.1.1.1 u.2.2.2.2) :
    Digit.Stored t.array.matrix t.charge X (finish t u) :=
  ⟨v.snapshot,v.stacked.1.attach_full v.stacked.2,v.stacked.1.attach_bands v.stacked.2,
    v.upright,v.tracks g,v.rows,v.cols⟩

theorem fresh : Flag.Renew.Fresh (finish t u) (200*span t) := by
  have h : (reclaim t u).1.count ≤ 200*span t := by
    change u.1.2.2.1.old.1 ≤ _
    have a : S₀.card ≤ t.rows := by simpa using card_le_univ S₀
    have q : 1 ≤ span t := Mid.span_pos _
    have g := v.width
    apply v.concise.trans
    unfold Tier.Study.span at *
    omega
  refine ⟨v.cols.trans ?_,fun i => (file_towers (reclaim t u).1 i).2.trans h,
    (count_refresh (reclaim t u)).trans h,fun i => (file_towers (reclaim t u).1 i).1⟩
  unfold Tier.Study.span
  omega

end Base

theorem land {S₀ : Selection t.rows} {u : Data F} (a : Ready t X S₀ u) :
    Station.Trimmed t (finish t u) (span t) ∧ t.read (finish t u) = X := by
  obtain ⟨n,inst,e,c,r,ρ,π,τ,s,Q,A₀,K,v,g⟩ := a
  have w := v.incumbent g
  have m := v.fresh.light (Nat.mul_pos (by decide) (Mid.span_pos t))
    (w.full.reader_ready v.pile)
  have y : t.read (finish t u) = X := v.snapshot
  exact ⟨⟨⟨y.symm ▸ w,v.pile,m,y.symm ▸ v.prepared⟩,y.symm ▸ v.simple⟩,y⟩

end NR15.Port
