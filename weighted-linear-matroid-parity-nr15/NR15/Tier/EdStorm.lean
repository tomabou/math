import NR15.Tier.EcStorm
import NR15.Flag.RatesEnvelope
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}

variable {K : Matrix (Fin n) (Fin n) F} {V : Grid F}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {ns Ns Hs as₀ bs : ι → ℕ} {ls : ι → Mem Bool}
  {ps : ι → Mem ℕ} {Ds : ι → Postorder.Split.Table} {ks : ι → Replace.Packet F}

open NR53.Nested NR53.Wedge.Spin.Deferred.Nested.Cut

open NR15.Root.Cargo NR15.Root.Pivot NR15.Root.Mid NR15.Digit NR15.Flag
open NR53.Branched.UpperFile NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Wedge.Recover
variable {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {u : NR15.Port.Data F} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {c : Upper (Fin n)} {r ρ : Fin n → Fin n} {π τ : Fin n → ℤ}
  {s : Fin n → Bool} {Q : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
  {z : Shelf F} {x : Pivot.Scroller F}


open NR15.Flag.StaticCost
variable {us : ι → NR15.Port.Data F}

abbrev BundleIn (F : Type) := ℕ × ℕ × ℕ × ℕ × NR15.Port.Data F

def subject (u : BundleIn F) : Slice.Show F :=
  let x := u.2.2.2.2.1.2.2
  Slice.ticket x.1.width u.1 u.2.1 u.2.2.1 u.2.1 x.1.old x.2.1 x.2.2 x.1.board.2.1
    x.1.board.2.2 x.1.board.2.2

theorem fixed_subject : Fixed F (subject (F:=F)) := by circuit

theorem fixed_return : Fixed F (fun v : BundleIn F × Grid F =>
    let x := v.1.2.2.2.2.1.2.2
    Pivot.wheel x.1 v.2 x.2.1 x.2.2) := by circuit

set_option maxHeartbeats 650000 in
theorem paid_base
    (w : ∀ i, Lines (Ns i) (Hs i) (as₀ i) (us i).1.2.2)
    (shape : ∀ i, StaticCost.Shape (Ns i) (Hs i) (Hs i)) (dt : 0 < δ) (bs : ι → ℕ) :
    Paid F (fun i => (Ns i,Hs i,as₀ i,bs i,us i))
      (fun i => launch_base (Ns i) (Hs i) (as₀ i) (us i))
      (fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0) := by
  let X := fun i => (Ns i,Hs i,as₀ i,bs i,us i)
  let T := fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0
  have h (i) : StaticCost.cap δ (Ns i) (Hs i) (Hs i) 0 0 ≤ T i :=
    (shape i).envelope_base dt
  have l (i) : Slice.price δ (Ns i) (Hs i) (Hs i) ≤ T i :=
    ((shape i).bounds dt).road.trans (h i)
  have b : Budget T := fun i => ((shape i).bounds dt).one.trans (h i)
  have g := paid_draft dt (fun i => (w i).1) (fun i => (w i).2) (fun i =>
    (us i).1.2.2.1.board.2.2)
  have z := (fixed_subject.paid X b).seq (g.mono l)
  exact (Paid.input.pair z).thenFixed fixed_return b

end NR15.Root.Solo.Relaunch

