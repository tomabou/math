import NR15.Flag.Seed
import NR15.Flag.Stops

/-! Full-horizon movement is isolated to the exceptional case.
The post-motion oracle consumes a maximum tight set in this case. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Phys NR53.Phys.Uncut
open Consent Finset Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {d : 0 < δ} {J : Issuer F}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {H N K B : I → ℕ}

local notation "A" => (fun i => rate δ (H i) (N i) (K i))
local notation "D" => (fun i => logFactor (200*N i))
local notation "R" => (fun i => Digit.Stage.record (T i) (X i))
local notation "P" => (fun i => source (T i) (X i) (H i))

variable (engine : Timeline.Track.Wide.Service J δ (Timeline.Track.Wide.price δ 6) logFactor)
include engine

section
variable (q : ∀ i, Waiting d (T i) (X i) (N i))
  (z : ∀ i, Shape (T i) (H i) (N i) (B i)) (l : ∀ i, B i ≤ K i)
  (e : ∀ i, H i ≤ K i)
include q z l e

theorem paid_large (v : ∀ i, wide (T i) (X i) = true) :
    Paced F P (fun i => Digit.bare (movedFrame (T i) (X i) (H i))) A D := by
  obtain ⟨W,_,p⟩ := Window.Wide.drive_send engine (fun i => (q i).equip)
    (fun i => (q i).eligible) (fun i => ⟨(q i).stock (z i),high_lo _ _⟩)
    (fun i => (q i).long_le (z i)) (fun i => (q i).seeded (z i)) d
  have y := (paid_session q z l).seq
    (p.mono (U:=A) (fun i => (q i).large_price (z i) (e i)))
  have c := (paid_start q z l).fst.snd
  have u := paid_receive (W:=W) (fun i => (q i).board) (rate_budget d z l)
    (fun i => (q i).axes (z i) (l i))
  refine (Paced.input.fst.seq ((c.pair y).thenPaid u)).congr (fun i => ?_)
  unfold movedFrame land duration
  rw [ite_eq_left (show scarce (T i) (freshen (T i) (X i)) = true from v i)]

end

local notation "K₀" => (fun i => tickets d (T i) (X i) (H i) (B i))
local notation "A₀" => (fun i => rate δ (H i) (N i) (K₀ i))

variable (u : ∀ i, Starts (T i) (X i) (H i) (N i) (B i))
  (q : ∀ i, Waiting d (T i) (X i) (N i))
include u q

theorem paid_land :
    Paced F P (fun i => Digit.bare (movedFrame (T i) (X i) (H i))) A₀ D := by
  have z := fun i => (u i).shape
  have l : ∀ i, B i ≤ K₀ i := fun i => big_enough d (q i).active
  apply Paced.split (meter d u) (Paced.input.fst.seq (paid_wide q z l))
  · exact paid_large engine (fun i => q i.val) (fun i => z i.val) (fun i => l i.val)
      (fun i => (q i.val).big i.property) (fun i => i.property)
  · exact paid_brief (fun i => q i.val) (fun i => z i.val) (fun i => l i.val)
      (fun i => i.property) (fun i => (q i.val).ordinary i.property)

theorem paid_moved :
    Paced F P (fun i => Digit.bare (moved d (T i) (X i) (H i))) A₀ D := by
  have z := fun i => (u i).shape
  have l : ∀ i, B i ≤ K₀ i := fun i => big_enough d (q i).active
  have c := Paced.input (F:=F) (a:=P) (T:=A₀) (Q:=D)
  have x := c.fst.fst.pair (paid_land engine u q)
  have y := c.fst.seq (paid_wide q z l)
  exact (x.pair y).seq (paid_finish d
    (fun i => (q i).after (z i).rank (z i).span) z l (fun i => (q i).active)
      (fun i => (u i).few) (fun i => (q i).big))

end NR15.Flag.Station

