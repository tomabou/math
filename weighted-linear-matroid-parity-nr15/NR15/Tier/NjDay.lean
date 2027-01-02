import NR15.Tier.NiDay
import NR15.Anchor.GlancePaid
import NR15.Terrain.Mark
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
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {δ : ℝ}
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

open NR15.Tenure NR15.Tune NR15.Terrain
variable {a : Design} {w ℓ : ℕ} {solver : Tools F δ}
  [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
local notation "X₀" => (Snapshot.chosen (Port.view t b))
local notation "Z₀" => (Snapshot.marks (Port.view t b))
local notation "V₀" => shadow t b K
local notation "h₀" => pitch a t w d
local notation "j₀" => latest (a.P (radius t)) clocks a.d
local notation "T₀" => a.target (radius t) w (latest (a.P (radius t)) clocks a.d)
local notation "B₀" => bid a t w
open NR15.Run
variable {U : Type} {xs : ι → U} {T : ι → ℝ} {Q : ι → ℕ} {ts : ι → Stage F}
  {ws ns ds : ι → ℕ} {cs : ι → Mem ℕ} {ys : ι → Bunch F} {bs : ι → Port.Book F}


open NR15.Root.Solo NR15.Marks
variable {S : ℝ} {stop₀ : Pop.StopPoint F} {out : Direct.Storage F} {y₀ j₁ : Mem Bool}
local notation "Y₀" => oldMark t.pairs y₀
local notation "J₀" => oldMark t.pairs j₁
local notation "pair₀" => choice y y₀ b
local notation "k₀" => distance (Snapshot.chosen (Port.view t b)) (oldMark t.pairs y₀)
local notation "P₀" => a.P (radius t)


def resumeAt (solver : Tools F δ) (a : Design) (t : Stage F) (w n d : ℕ) [NeZero n]
    (clocks : Mem ℕ) (b : Port.Book F) (o : Pop.StopPoint F) :=
  let i := o.1-1
  let j := latest (a.P (radius t)) clocks a.d
  let T := a.target (radius t) w j
  (i,launched solver t (pitch a t w d) n i T clocks b o.2.2.2 o.2.2.1 o.2.1)

def reopen (solver : Tools F δ) (a : Design) (t : Stage F) (w n d : ℕ) [NeZero n]
    (clocks : Mem ℕ) (y : Bunch F) (b : Port.Book F) :=
  resumeAt solver a t w n d clocks b ((attempt a t w n d clocks y b).exit solver.opening)

structure Charges (solver : Tools F δ) (a : Design) (t : Stage F) (w n d : ℕ) [NeZero n]
    (clocks : Mem ℕ) (b : Port.Book F) (i : ℕ) (y : Bunch F) (y₀ j₁ : Mem Bool) (S : ℝ) : Prop where
  level : i < a.d
  far : (pitch a t w d).far i ≤ (pitch a t w d).H
  run : Restore.Admitted solver.ex solver.solver δ (pitch a t w d) n t.pairs i (a.target (radius t) w (latest (a.P (radius t)) clocks a.d)) (bid a t w) (2*(distance (Port.view t b).chosen (oldMark t.pairs y₀)))
    (Pop.totalCost (pitch a t w d) i ((distance (Port.view t b).chosen (oldMark t.pairs y₀)))) b.1.1 j₁ (choice y y₀ b)
  price : openingPrice δ t (pitch a t w d) i (a.target (radius t) w (latest (a.P (radius t)) clocks a.d)) (bid a t w) (2*(distance (Port.view t b).chosen (oldMark t.pairs y₀))) (Pop.totalCost (pitch a t w d) i ((distance (Port.view t b).chosen (oldMark t.pairs y₀)))) b j₁ ≤ S

def Reopened (solver : Tools F δ) (a : Design) (t : Stage F) (w n d : ℕ) [NeZero n]
    (clocks : Mem ℕ) (y : Bunch F) (b : Port.Book F) (S : ℝ) :=
  let p := attempt a t w n d clocks y b
  let o := p.exit solver.opening
  p.Cleared δ solver.opening solver.constant S ∧
    Charges solver a t w n d clocks b (o.1-1) o.2.1 o.2.2.1 o.2.2.2 S

theorem Reopened.mono {S' : ℝ} (h : Reopened solver a t w n d clocks y b S) (e : S ≤ S') :
    Reopened solver a t w n d clocks y b S' := by
  obtain ⟨q,z⟩ := h
  refine ⟨?_,⟨z.level,z.far,z.run,z.price.trans e⟩⟩
  intro k p
  obtain ⟨l,v,r⟩ := q k p
  exact ⟨l,v,r.trans e⟩

end NR15.Anchor

