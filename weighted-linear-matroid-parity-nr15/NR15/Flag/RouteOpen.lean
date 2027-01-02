import NR15.Flag.RouteGood
import NR15.Route.BirthPace
import NR15.Tier.NpDay
import NR15.Anchor.SpecialPaid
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



variable {us : ι → Port.Data F} {vs : ∀ i, (ts i).Snapshot}
local notation "src₁" => fun i => Engine.packet (ts i) (us i)
local notation "full₁" => fun i => fullPay a δ (ts i)

theorem paced_cold (b : Budget T) (v : Paced F x us T Q) :
    Paced F x (fun i => cold (us i)) T Q := by
  have p := ((Fixed.bit (F:=F) false).paid x b).paced Q
  exact p.pair (v.pair ((fixed_blank.paid x b).paced Q))

theorem paced_hot (b : Budget T) (v : Paced F x us T Q)
    (q : Paced F x (fun i => (ss i).pack) T Q) :
    Paced F x (fun i => hot (us i) (ss i)) T Q := by
  have p := ((Fixed.bit (F:=F) true).paid x b).paced Q
  exact p.pair (v.pair q)

theorem open_toll (a : Design) (t : Stage F) (ok : a.Ready δ) :
    Boundary.toll t ≤ fullPay a δ t := by
  have l := Terrain.positive t
  exact Anchor.test_cost a ok.pos (ok.small.trans (by norm_num)) _
    (Nat.le_mul_of_pos_right _ l)

theorem paced_begin_test (ok : a.Ready δ) (ts : ι → Stage F) (us : ι → Port.Data F) :
    Paced F (fun i => Engine.packet (ts i) (us i))
      (fun i => decide (cutoff (radius (ts i)) < (Port.view (ts i) (us i).2).live.card))
      (fun i => fullPay a δ (ts i)) (depth ts) := by
  let X := fun i => Engine.packet (ts i) (us i)
  let T₀ := fun i => fullPay a δ (ts i)
  have l (i) : Boundary.toll (ts i) ≤ T₀ i := open_toll a _ ok
  have b : Budget T₀ := fun i => (toll_one _).trans (l i)
  have h := Paced.input (F:=F) (a:=X) (T:=T₀) (Q:=depth ts)
  have w := paced_mask_size (ns:=fun i => (ts i).rows)
    (f:=fun i => (us i).2.1.2) h.fst.fst.fst.fst.fst h.fst.snd.snd.fst.snd b
    (fun i => (toll_rows _).trans (l i))
  exact ((paced_cutoff l h.snd).pair w).thenFixed (Fixed.left.lt .right) b

end NR15.Route

