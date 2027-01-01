import FastLDMI.Blocking.Pipe.Tier.LiteEmptyInstaller

/-! The front is parameterized by the numeric provider. Its definition quantifies over concrete runs, and every admissible provider yields the very same CPU result and time. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

variable {u v : Answer d D K}
open Lite.Hardware

def Path (z : BandInput d V W D K) (y : Prepared d D K) (u : Answer d D K) :=
  ∃ h short, ∃ a : Ready z y,
    ∀ p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity),
      p.Valid (pilot h short a).base (preparedZone z y).plan.row z.raw →
      Session y.data.base (publicSetup z y).value.names (pilot h short a) p
        (Fuel.store d.capacity) d.trail y.labels u (Numeric.walk p.invoice u.value.1.record)

theorem Path.unique (f : Path z y u) (g : Path z y v) : u = v := by
  obtain ⟨h,s,a,r⟩ := f
  obtain ⟨_,_,_,t⟩ := g
  have k := Lite.Hardware.Backend.virtual_ok (pilot h s a).base (preparedZone z y).plan.row
    z.raw (Ticket D d.capacity)
  exact ((r _ k).unique (t _ k)).1

theorem path_ok (f : Perform z y u) :
    ∃ v, Path z y v ∧ v.value = u.value ∧ v.cost ≤ 128*u.cost := by
  obtain ⟨h,s,a,k⟩ := f
  obtain ⟨v,j,e,t⟩ := callback_ok (installed_ready h s a) k
  refine ⟨_,⟨h,s,a,?_⟩,e,t⟩
  rw [public_names]
  exact fun _ b => j.served (installed_ready h s a) b

theorem Path.online (f : Path z y u) {n : ℕ} {s : Numeric.Service d.capacity V W K}
    (ok : s.Valid n) (e : s.value = z.raw)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y) :
    Session y.data.base (publicSetup z y).value.names (pilot h short a)
      (Lite.Hardware.Backend.numeric (pilot h short a).base (preparedZone z y).plan.row
        (Ticket D d.capacity) s) (Fuel.store d.capacity) d.trail y.labels u
      (Numeric.rounds s u.value.1) := by
  obtain ⟨_,_,_,t⟩ := f
  have k := Lite.Hardware.Backend.numeric_ok ok (pilot h short a).base (preparedZone z y).plan.row
    (Ticket D d.capacity)
  rw [e] at k
  rw [←Lite.Hardware.Backend.exact_rounds (a₀:=(pilot h short a).base)
    (o₀:=(preparedZone z y).plan.row) ok]
  exact t _ k

end BandInput.Swift
end
end FastLDMI.Blocking.Tree


