import FastLDMI.Audit.Outside.Schedule
import FastLDMI.Blocking.Pipe.Wide.Switch

/-!
# Both branches of the actual power test with their installation calls

`wide` passes the returned slot record and the returned height directly.
The existential below is just a proof of balance for that exact record.
`choose` uses `small` (the powers with exponents 40 and 7). It calls
exactly the selected program and retains the charge of the same test.
-/
namespace FastLDMI.Blocking.Tree.Tier.Payments
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Sum Global.Finder Boarding
open Board Tips
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I]

def wide (ω : BandInput.Swift.Reader) (y : Wide.Blueprint) (tt : Axis T)
    (ll : Axis (Axes T I)) (n : ℕ) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    Arms.Query.Ordinary T (Axes T I) K :=
  fun input out time =>
    let G := input.2.2
    let a := y.install n G
    let cost := fields 3+callWith 3+a.cost+fields 2+fields 8+fields 5+fields 3+
      produce 3+callWith 12+produce 2
    ∃ (b : Curve.Balanced a.value.1.area) (t : ℕ),
      Wide.Mounted.Transport tt ll s H y.kit.kernels ω a.value.1.tools a.value.2 b
        input.1 input.2.1 G out t ∧ time = cost+t

theorem wide_exact (ω : BandInput.Swift.Reader) (y : Wide.Blueprint) (tt : Axis T)
    (ll : Axis (Axes T I)) (n : ℕ) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    wide ω y (K:=K) tt ll n s H = Wide.Mounted.task ω y tt ll n s H := by
  funext input out time
  apply propext
  simp only [wide,Wide.Mounted.task,Wide.Blueprint.prep]
  constructor
  · rintro ⟨b,t,e,h⟩
    exact ⟨_,_,b,t,rfl,e,h⟩
  rintro ⟨i,k,b,t,p,e,h⟩
  rw [p]
  exact ⟨b,t,e,h⟩

def choose (ω : BandInput.Swift.Reader) (y : Wide.Blueprint) (z : Format.Kit)
    (E : MM.Seed) (tt : Axis T) (ll : Axis (Axes T I)) (n : ℕ)
    (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    Arms.Query.Ordinary T (Axes T I) K :=
  fun input out time =>
    let a := Wide.Combined.small n input.2.2
    let c := if a.value then wide ω y tt ll n s H else epoch z E tt ll n s H
    ∃ t, c input out t ∧
      time = fields 3+callWith 2+a.cost+test1+fetch1+callWith 6+t+produce 2

theorem choose_exact (ω : BandInput.Swift.Reader) (y : Wide.Blueprint) (z : Format.Kit)
    (E : MM.Seed) (tt : Axis T) (ll : Axis (Axes T I)) (n : ℕ)
    (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    choose ω y z E (K:=K) tt ll n s H =
      (Wide.Combined.combine Wide.Combined.tested (Wide.Mounted.catalog ω y)
        (Epoch.Mounted.catalog z E)).task tt ll n s H := by
  unfold choose
  simp only [wide_exact,epoch_exact]
  rfl

end
end FastLDMI.Blocking.Tree.Tier.Payments
