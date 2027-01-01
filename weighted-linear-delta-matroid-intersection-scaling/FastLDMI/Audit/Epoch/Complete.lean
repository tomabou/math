import FastLDMI.Audit.Epoch.Evaluate
import FastLDMI.Audit.Epoch.Period

/-! End-to-end replacement of the two-stage column accounting in an
admissible epoch period. The conclusion is equality at each result
record, including the scalar cost, without changing the caller's bound. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}


open Numeric Numeric.Power
open Tree Tree.BandInput
open MM (Result)
variable {V B : Type} {d : Curve.Sizes} {x : Curve.Schedule} {live : Tree.SetOf d}
    {z : BandInput d V B D K} {b : Curve.Balanced d} {a : ℕ}
    {p : SearchResult d D K} {y : Result (Tree.BandInput.Reply d D K)}
    {r : Result (List (Table d.capacity K))}


def PhysicalRound (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (input : Tree.BandInput.Prepared d D K)
    (p : SearchResult d D K) (r : Result (List (Table d.capacity K))) :=
  ∃ t : Scalar.accurate z.raw input.ordinary d.side d.localRank input.data,
    Evaluate input.data (columnService x d z.table z.lens)
      (numericOrder d.capacity) (numericOrder_dense d.capacity) z.raw z.sources input.live
      input.color d.side d.levels (Fuel.store d.capacity) d.levels d.trail false
      (.delayed (hotTile (Mosaic.side_pos b) t)) input.labels p r

theorem PhysicalRound.unique {i : Tree.BandInput.Prepared d D K}
    {p' : SearchResult d D K} {r' : Result (List (Table d.capacity K))}
    (h : PhysicalRound z x b i p r) (g : PhysicalRound z x b i p' r') :
    p = p' ∧ r = r' := by
  obtain ⟨_,s⟩ := h
  obtain ⟨_,t⟩ := g
  exact s.unique t

theorem Round.execute {i : Tree.BandInput.Prepared d D K}
    (u : i.ordinary = i.live \ z.sources) (h : Round z x b i p r) :
    PhysicalRound z x b i p r := by
  rcases i with ⟨_,_,_,_,ordinary,_,_⟩
  dsimp only at u
  subst ordinary
  obtain ⟨t,k⟩ := h
  exact ⟨t,k.execute (Mosaic.side_pos b) t⟩

def PhysicalPeriod (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (y : Result (Tree.BandInput.Reply d D K)) :=
  let i := (z.enter x b).value
  ∃ p r, PhysicalRound z x b i p r ∧ y = publish z x b p r

theorem PhysicalPeriod.unique {y' : Result (Tree.BandInput.Reply d D K)}
    (h : PhysicalPeriod z x b y) (v : PhysicalPeriod z x b y') : y = y' := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨_,_,v,rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := h.unique v
  rfl

theorem measured (price : Numeric.Rates x a d) (e : 0 < x.base)
    (v : z.Admitted x price.shape live) (h : z.Period x price.shape y) :
    PhysicalPeriod z x price.shape y := by
  obtain ⟨p,r,k,rfl⟩ := (period_iff price e v).mp h
  exact ⟨p,r,k.execute (by rw [v.entered price e];rfl),rfl⟩

theorem exact_period (price : Numeric.Rates x a d) (e : 0 < x.base)
    (v : z.Admitted x price.shape live) :
    z.Period x price.shape y ↔ PhysicalPeriod z x price.shape y := by
  refine ⟨measured price e v,?_⟩
  intro t
  obtain ⟨_,u,_⟩ := Tree.BandInput.period_spec price e v
  rw [t.unique (measured price e v u)]
  exact u

theorem complete_period (price : Numeric.Rates x a d) (e : 0 < x.base)
    (v : z.Admitted x price.shape live) :
    ∃ y, PhysicalPeriod z x price.shape y ∧ ∃ out, z.Certified x price.shape a live y out := by
  obtain ⟨y,k,t⟩ := Tree.BandInput.period_spec price e v
  exact ⟨y,measured price e v k,t⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
