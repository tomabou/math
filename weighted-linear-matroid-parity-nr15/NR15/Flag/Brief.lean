import NR15.Flag.Stationary

/-! Paid movement after a failed stationary call. The fresh restart
refreshes the archive and initializes a separate ranked block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool
open Consent Finset Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F}
  {H N K B : I → ℕ}

def start (t : Digit.Stage F) (s : Digit.Frame F) :=
  Consent.source t (freshen t s) (order t s s.1.1)
def source (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) := (t.record s,h)

local notation "A" => (fun i => rate δ (H i) (N i) (K i))
local notation "D" => (fun i => logFactor (200*N i))
local notation "R" => (fun i => Digit.Stage.record (T i) (X i))
local notation "P" => (fun i => source (T i) (X i) (H i))

variable {d : 0 < δ} (q : ∀ i, Waiting d (T i) (X i) (N i))
  (z : ∀ i, Shape (T i) (H i) (N i) (B i)) (l : ∀ i, B i ≤ K i)
include q z l

theorem paid_start :
    Paced F R (fun i => start (T i) (X i)) A D := by
  have y := Paced.input (F:=F) (a:=R) (T:=A) (Q:=D)
  have x := (y.pair y.snd.fst.fst).seq
    (paid_restart d (fun i => (q i).current.toState) z l (fun i => (q i).current.stay))
  exact (y.fst.pair x.fst).pair x.snd

theorem paid_wide :
    Paced F R (fun i => wide (T i) (X i)) A D :=
  (paid_start q z l).fst.thenPaid
    ((paid_scarce T (fun i => freshen (T i) (X i))).mono (fun i =>
      ((q i).prepared.work (z i).rank (z i).span).trans
        ((z i).room d ((z i).solid.trans_le (l i)))))

theorem paid_brief (v : ∀ i, wide (T i) (X i) ≠ true)
    (e : ∀ i, block (T i) (X i) (H i) ≤ K i) :
    Paced F P (fun i => Digit.bare (movedFrame (T i) (X i) (H i))) A D := by
  let m (i : I) := Chart.renew (page (T i) (X i) (X i).1.1) (X i).2.2
  let V (i : I) := order (T i) (X i) (X i).1.1
  obtain ⟨_,_,p⟩ := paid_short (V:=V) d (fun i => (q i).prepared)
    (fun i => (z i).rank) (fun i => (z i).span)
    (fun i => (q i).current.stay.filled (m:=m i))
    (fun i => (q i).current.stay.rank (m:=m i) _)
  have x := p.mono (U:=A) (fun i => (short_le d).trans (rate_mono (e i)))
  have y := Paced.input (F:=F) (a:=P) (T:=A) (Q:=D)
  refine (((y.fst.seq (paid_start q z l)).pair y.snd).thenPaid x.snd.fst).congr
    (fun i => ?_)
  unfold movedFrame land duration
  rw [ite_eq_right (show scarce (T i) (freshen (T i) (X i)) ≠ true from v i)]
  rfl

end NR15.Flag.Station

