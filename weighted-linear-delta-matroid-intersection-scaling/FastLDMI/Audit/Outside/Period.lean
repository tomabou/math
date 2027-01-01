import FastLDMI.Audit.Outside.Hold
import FastLDMI.Audit.Epoch.Complete

/-!
# The epoch caller with demand-driven replay and streamed decoding

One installation and one compiled stack are enough. The only
existential proof in `Start` witnesses correctness of factors already
built by the caller and is definitionally irrelevant to execution.
`Period` retains the answer, elapsed time and certification of the
admitted public period.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit.Demand
open Finset LDMI Micro Arms.Dag Spool Control
open MM (Result)
open Numeric Numeric.Power Setup
open Tree Tree.BandInput
noncomputable section

variable {V B K D : Type} [Field K] [DecidableEq K]
    {d : Curve.Sizes} {x : Curve.Schedule} {live : Tree.SetOf d}
    {z : BandInput d V B D K} {b : Curve.Balanced d} {a : ℕ}
    {p p' : SearchResult d D K} {y y' : Result (Tree.BandInput.Reply d D K)}
    {r r' : Result (List (Table d.capacity K))} {i : Tree.BandInput.Prepared d D K}

def Start (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (i : Tree.BandInput.Prepared d D K)
    (p : SearchResult d D K) (r : Result (List (Table d.capacity K))) :=
  let o := numericOrder d.capacity
  let cap := Fuel.store d.capacity
  let kit := Setup.compile o (numericOrder_dense d.capacity) z.raw z.sources i.live i.color
    d.side d.levels cap false
  ∃ t : Scalar.accurate z.raw i.ordinary d.side d.localRank i.data,
    let w := lagZone o z.raw z.sources i.live i.color cap false
      (.delayed (hotTile (Mosaic.side_pos b) t))
    ∃ q, Process i.data (columnService x d z.table z.lens) w kit.value.names kit.value.masks
        cap d.levels d.trail i.labels q r ∧
      p = ⟨q.value,callWith 8+kit.cost+fields 8+callWith 8+q.cost+produce 1⟩

theorem Start.unique (h : Start z x b i p r) (e : Start z x b i p' r') : p = p' ∧ r = r' := by
  obtain ⟨_,_,f,rfl⟩ := h
  obtain ⟨_,_,g,rfl⟩ := e
  obtain ⟨rfl,rfl⟩ := f.unique g
  exact ⟨rfl,rfl⟩

theorem start (h : PhysicalRound z x b i p r) : Start z x b i p r := by
  obtain ⟨t,q,a,rfl⟩ := h
  exact ⟨t,q,process a,rfl⟩

def Period (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (y : Result (Tree.BandInput.Reply d D K)) :=
  let i := z.enter x b
  ∃ p r, Start z x b i.value p r ∧
    let u := z.extract i.value p
    y = ⟨⟨i.value.cache,i.value.pages,i.value.live,p.value.2.colors,u.value⟩,
      callWith 3+i.cost+callWith 12+p.cost+callWith 3+r.cost+callWith 3+u.cost+fields 5+produce 5⟩

theorem Period.unique (h : Period z x b y) (e : Period z x b y') : y = y' := by
  obtain ⟨_,_,f,rfl⟩ := h
  obtain ⟨_,_,g,rfl⟩ := e
  obtain ⟨rfl,rfl⟩ := f.unique g
  rfl

theorem execute (h : PhysicalPeriod z x b y) : Period z x b y := by
  obtain ⟨p,r,k,rfl⟩ := h
  exact ⟨p,r,start k,rfl⟩

theorem same (price : Numeric.Rates x a d) (e : 0 < x.base)
    (v : z.Admitted x price.shape live) :
    z.Period x price.shape y ↔ Period z x price.shape y := by
  refine ⟨fun h => execute (measured price e v h),?_⟩
  intro h
  obtain ⟨_,k,_⟩ := Tree.BandInput.period_spec price e v
  rw [h.unique (execute (measured price e v k))]
  exact k

theorem complete (price : Numeric.Rates x a d) (e : 0 < x.base)
    (v : z.Admitted x price.shape live) :
    ∃ y, Period z x price.shape y ∧ ∃ out, z.Certified x price.shape a live y out := by
  obtain ⟨y,h,t⟩ := complete_period price e v
  exact ⟨y,execute h,t⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit.Demand
