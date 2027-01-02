import NR15.Flag.ExitBudget
import NR15.Anchor.GlancePower
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks
open NR15.Root.Solo.Relaunch NR15.Payments NR15.Stairs.Gangway
open NR15.Flag.StaticCost NR15.Flag.Lookahead
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option quotPrecheck false
open NR15.Tenure NR15.Tune NR15.Terrain
variable {a : Design} {w ℓ : ℕ} {solver : Tools F δ}
  [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
local notation "X₀" => (Port.view t b).chosen
local notation "Z₀" => (Port.view t b).marks
local notation "V₀" => shadow t b K
local notation "h₀" => pitch a t w d
local notation "j₀" => latest (a.P (radius t)) clocks a.d
local notation "T₀" => a.target (radius t) w (latest (a.P (radius t)) clocks a.d)
local notation "B₀" => bid a t w
open NR15.Run
variable {U : Type} {xs : ι → U} {T : ι → ℝ} {Q : ι → ℕ} {ts : ι → Stage F}
  {ws ns ds : ι → ℕ} {cs : ι → Mem ℕ} {ys : ι → Bunch F} {bs : ι → Port.Book F}

theorem paced_plan (a : Design)
    (b : Budget T) (l : ∀ i, (radius (ts i):ℝ) ≤ T i) :
    Paced F (fun i => Engine.packet (ts i) (ws i,ns i,ds i,cs i,ys i,bs i))
      (fun i => attempt a (ts i) (ws i) (ns i) (ds i) (cs i) (ys i) (bs i)) T Q := by
  let X := fun i => Engine.packet (ts i) (ws i,ns i,ds i,cs i,ys i,bs i)
  have h := Paced.input (F:=F) (a:=X) (T:=T) (Q:=Q)
  have r := h.snd
  have w := h.fst.snd.fst
  have n := h.fst.snd.snd.fst
  have d := h.fst.snd.snd.snd.fst
  have c := h.fst.snd.snd.snd.snd.fst
  have y := h.fst.snd.snd.snd.snd.snd.fst
  have z := h.fst.snd.snd.snd.snd.snd.snd
  have p := h.fst.fst.fst.fst
  have s : Paced F X (fun i => span (ts i)) T Q :=
    p.thenFixed ((Fixed.num 20).times (Fixed.right.inc .left)) b
  have key := compute_pitch a b l r w s d
  have j := ((a.compute_P b l r).pair c).thenFixed (fixed_latest .left .right a.d) b
  have f := a.compute_f b l r
  have t := compute_target a b l r w c
  have tail := z.fst.fst.pair (z.snd.snd.fst.pair (j.pair (f.pair t)))
  exact key.pair (n.pair (p.snd.pair (p.fst.pair (y.pair tail))))

theorem paced_attempt (ok : a.Ready δ)
    (l : ∀ i, (radius (ts i):ℝ) ≤ T i)
    (paid : ∀ i, (attempt a (ts i) (ws i) (ns i) (ds i) (cs i) (ys i) (bs i)).Cleared δ
      solver.opening solver.constant (T i)) :
    Paced F (fun i => Engine.packet (ts i) (ws i,ns i,ds i,cs i,ys i,bs i))
      (fun i => (attempt a (ts i) (ws i) (ns i) (ds i) (cs i) (ys i) (bs i)).exit solver.opening)
      T (fun i => (ts i).limit 1) := by
  let plan := fun i => attempt a (ts i) (ws i) (ns i) (ds i) (cs i) (ys i) (bs i)
  have b : Budget T := fun i => (paid i).bound.1
  have h := Pop.March.paced_exit plan solver.pos paid a.d (fun _ => le_refl _)
  exact (paced_plan a b l).seq (paced_within (ts:=ts) ok h)

end NR15.Anchor
