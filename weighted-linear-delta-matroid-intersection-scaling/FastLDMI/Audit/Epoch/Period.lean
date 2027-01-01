import FastLDMI.Audit.Epoch.Launch

/-! Instantiation with the actual delayed matrix, charged column
service and balanced sizes used by the epoch branch. -/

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

def Round (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (input : Tree.BandInput.Prepared d D K)
    (p : SearchResult d D K) (r : Result (List (Table d.capacity K))) :=
  ∃ t : Scalar.accurate z.raw input.ordinary d.side d.localRank input.data,
    Launched (columnService x d z.table z.lens)
      (numericOrder d.capacity) (numericOrder_dense d.capacity) z.raw z.sources input.live
      input.color d.side d.levels (Fuel.store d.capacity) d.levels d.trail false
      (.delayed (hotTile (Mosaic.side_pos b) t)) input.labels p r

theorem Round.erase {t : Tree.BandInput.Prepared d D K} (h : Round z x b t p r) :
    z.Routed t b p ∧ r = z.deliveries x p := by
  obtain ⟨t,g⟩ := h
  exact ⟨⟨t,g.erase.1⟩,g.erase.2⟩

theorem round (price : Numeric.Rates x a d) (e : 0 < x.base)
    (v : z.Admitted x price.shape live)
    (h : z.Routed (z.enter x price.shape).value price.shape p) :
    Round z x price.shape (z.enter x price.shape).value p (z.deliveries x p) := by
  rw [v.entered price e] at h ⊢
  obtain ⟨t,j⟩ := h
  exact ⟨t,launch (price.service z.table z.lens le_rfl v.global) rfl v.guide v.hue
    (capacity price.shape) (v.storage price.shape) (positive_trail price.shape) j⟩

def publish (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (p : SearchResult d D K) (r : Result (List (Table d.capacity K))) :=
  let i := z.enter x b
  let u := z.extract i.value p
  Result.mk (Tree.BandInput.Reply.mk (d:=d) i.value.cache i.value.pages i.value.live
    p.value.2.colors u.value)
    (callWith 3+i.cost+callWith 12+p.cost+callWith 3+r.cost+callWith 3+u.cost+fields 5+produce 5)

def Period (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (y : Result (Tree.BandInput.Reply d D K)) :=
  ∃ p r, Round z x b (z.enter x b).value p r ∧ y = publish z x b p r

theorem Period.erase (h : Period z x b y) : z.Period x b y := by
  obtain ⟨p,r,q,rfl⟩ := h
  rw [q.erase.2]
  exact ⟨p,q.erase.1,rfl⟩

theorem period_iff (price : Numeric.Rates x a d) (e : 0 < x.base)
    (v : z.Admitted x price.shape live) :
    z.Period x price.shape y ↔ Period z x price.shape y := by
  refine ⟨?_,Period.erase⟩
  rintro ⟨p,j,rfl⟩
  exact ⟨p,_,round price e v j,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
