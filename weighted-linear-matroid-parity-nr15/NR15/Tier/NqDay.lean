import NR15.Flag.RouteData
import NR15.Tier.NpDay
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
open NR15.Stairs.Gangway
variable {xs : ι → Data F} {z : Sheet t} {d₁ : Data F} {zs : ∀ i, Sheet (ts i)}

def broad (t : Stage F) (x : Data F) :=
  x.1 && decide (cutoff (radius t) < (Port.view t (Row.read x.2.2).b).live.card)

theorem Good.broad_iff (g : Good a t z d₁) : broad t d₁ = true ↔ z.wide := by
  rcases g with ⟨u,s,S,K,rfl,rfl,_⟩ | ⟨u,q,rfl,_⟩
  · simp only [broad,hot,Row.round,Bool.true_and,decide_eq_true_eq]
    rfl
  · exact iff_of_false (by simp [broad,cold]) q

theorem paced_broad (v : ∀ i, Boundary.toll (ts i) ≤ T i)
    (h : Paced F x (fun i => Engine.packet (ts i) (xs i)) T Q) :
    Paced F x (fun i => broad (ts i) (xs i)) T Q := by
  have b : Budget T := fun i => (toll_one _).trans (v i)
  have l (i) := (toll_rows (ts i)).trans (v i)
  have d := h.fst.snd
  have m := d.snd.snd.snd.snd.snd.snd.snd.snd.fst.snd
  have n := paced_mask_size (ns:=fun i => (ts i).rows)
    (f:=fun i => (Row.read (xs i).2.2).b.1.2) h.fst.fst.fst.fst.fst m b l
  have e := ((paced_cutoff v h.snd).pair n).thenFixed (Fixed.left.lt .right) b
  exact (d.fst.pair e).thenFixed (Fixed.left.both .right) b

end NR15.Route
