import NR15.Route.Pace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w

open NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Stairs.Gangway
variable {ts : ι → Stage F} {ss rs : ι → Row F} {ms js : ι → ℕ} {bs : ι → Port.Book F}
  {os : ι → Direct.Storage F} {cs : ι → Mem ℕ} {ys : ι → Bunch F}
  {A₀ A₁ : Type} {x : ι → A₀} {v : ι → A₁} {T : ι → ℝ} {Q : ι → ℕ}



theorem paced_recover (z : ∀ i, Boundary.toll (ts i) ≤ T i)
    (h : Paced F x (inputs ts ss) T Q)
    (b : Paced F x bs T Q) (o : Paced F x os T Q) :
    Paced F x (fun i => recover (ts i) (bs i) (os i)) T Q := by
  have f : Budget T := fun i => (toll_one _).trans (z i)
  have l (i) : ((ts i).rows:ℝ) ≤ T i := (toll_rows _).trans (z i)
  have s := h.fst.fst.fst.fst.fst
  exact (s.pair (o.fst.pair (b.pair o.snd))).thenPaid
    (paid_rebook f l (fun i => (os i).1) bs (fun i => (os i).2.1) (fun i => (os i).2.2.1)
      (fun i => (os i).2.2.2))

theorem paced_later (z : ∀ i, Boundary.toll (ts i) ≤ T i)
    (h : Paced F x (inputs ts ss) T Q)
    (c : Paced F x cs T Q) (y : Paced F x ys T Q) (b : Paced F x bs T Q) :
    Paced F x (fun i => ((ss i).later (cs i) (ys i) (bs i)).pack) T Q := by
  have f : Budget T := fun i => (toll_one _).trans (z i)
  have s := h.fst.snd
  have r := s.snd.snd.snd.fst.thenFixed (Fixed.var.inc (.num 1)) f
  exact s.fst.pair (s.snd.fst.pair (s.snd.snd.fst.pair (r.pair (c.pair (y.pair b)))))

theorem paced_winRow (z : ∀ i, Boundary.toll (ts i) ≤ T i)
    (h : Paced F x (inputs ts ss) T Q)
    (c : Paced F x cs T Q) (b : Paced F x bs T Q) (o : Paced F x os T Q) :
    Paced F x (fun i => (winRow (ts i) (ss i) (cs i) (bs i) (os i)).pack) T Q := by
  have w := paced_recover z h b o
  have l := (repost h w).thenPaid ((paid_trim ts _).mono z)
  exact paced_later z h c o.fst l

end NR15.Route

