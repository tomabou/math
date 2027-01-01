import FastLDMI.PageAudit.Store
import FastLDMI.Execution.Control.Offer
import FastLDMI.Blocking.Pipe.Tier.LiteVisible

namespace FastLDMI.PageAudit
open LDMI Steps
open Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Spool
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Lite.PeakAudit Control
open Arithmetic.Trigger

noncomputable section
variable {n k : ℕ} {K : Type} [Field K] [DecidableEq K]

/-! The same inventory supplies both columns of a terminal bid. A failed poll sees only
the outer option. The positive branch exposes row handles and stores a support report
for the next controller. -/

variable {X D : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
variable (a : Lite.Layout (Fin n) q) (l : List (Inventory n)) (left right : Space n K)

def two (b : Bid D (Fin n) K) : Evaluation (File D (Fin n) K) :=
  let x := pack a.area b.x left l
  let y := pack a.area b.y right l
  ⟨⟨b.token,x.value,y.value⟩,
    [.load,.load,.load,.load,.load,.load,.store,.store,.store,.jump] ++
    x.events ++ [.load,.load,.load,.store,.store,.store,.jump] ++
    y.events ++ [.allocate,.store,.store,.store,.jump]⟩

def dispatch : Option (Bid D (Fin n) K) →
    Evaluation (Output (Fin n) (Bid D (Fin n) K) (Option (Bid D (Fin n) K)))
  | none => ⟨none,[.tag,.branch,.literal,.store,.jump]⟩
  | some b =>
    let z := two a l left right b
    ⟨some (⟨some (expose a z.value),none,true⟩,none),
      [.tag,.branch,.load,.jump] ++ z.events ++
      [.allocate,.store,.allocate,.store,.store,.store,.allocate,.store,.store,
        .allocate,.store,.load,.store,.jump]⟩

variable (h : Ordered a.area a.area.levels l)

theorem levels : 0 < a.area.levels := by rw [a.levels]; exact q.positive

include h in
theorem offered (b : Bid D (Fin n) K) :
    expose a (two a l left right b).value = b ∧
    (two a l left right b).value.y.bits = (Row.ofRow a.area b.y).bits := by
  have x := row_ok a.valid (levels a) h b.x left
  have y := row_ok a.valid (levels a) h b.y right
  simp only [two,expose,x.1,y.1,y.2.1,and_self]

include h in
theorem dispatch_ok (b : Option (Bid D (Fin n) K)) :
    Within (dispatch a l left right b) (dispatchBid a (numericOrder n) b) := by
  cases b with
  | none => exact ⟨rfl,(show 5 ≤ 8 by decide)⟩
  | some b =>
    have x := pack_cost a.valid (levels a) h b.x left
    have y := pack_cost a.valid (levels a) h b.y right
    refine ⟨?_,?_⟩
    · simp only [dispatch,(offered a l left right h b).1,dispatchBid,
        Row.pack_eq a.valid,Row.read_ok a.valid]
    simp only [dispatch,two,dispatchBid,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 46 + 2 * 7 + _ + _
    omega

/-! Only the stored report controls the charged branch of offerTest. Both outcomes use the
same token and handles delivered at terminal receipt. -/

section

variable {X D : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
variable (a : Lite.Layout (Fin n) q) (l : List (Inventory n)) (left right : Space n K)

theorem poll_ok (h : Ordered a.area a.area.levels l) (w : Scalar.Zone (Fin n) X K)
    (t : ℕ) (b : Bid D (Fin n) K) :
    poll a w t (two a l left right b).value = offerTest a w (t,some b) := by
  obtain ⟨u,v⟩ := offered a l left right h b
  have x := congrArg Bid.x u
  have y := congrArg Bid.y u
  simp only [expose] at x y
  simp only [Arithmetic.Trigger.poll,v,restore (report_exact _ _).1,offerTest,x,y]

end

/-! The actual Swift face supplies exactly the descending inventory. Warmup pays for
preparing it once, preserving the charges for all unrelated installation work. A later
bid reuses the immutable result. -/

section

open Blocking.Tree.BandInput.Swift
variable {d : Curve.Sizes} {D : Type}

def stock (v : Face d D K) (prior : Fin d.capacity → Option (ℕ × ℕ)) :=
  train d.side prior v.sources (Bank.rows v.ordinary d.side d.levels)

omit [DecidableEq K] in
theorem stocked (v : Face d D K) (g : Curve.Balanced d) (t : d.levels*d.levels ≤ d.side)
    (prior : Fin d.capacity → Option (ℕ × ℕ)) :
    Ordered (v.pilot g t).base.area (v.pilot g t).base.area.levels (stock v prior).value :=
  (train_ok d.side prior v.sources (Bank.rows v.ordinary d.side d.levels)).1

theorem prepaid (v : Face d D K) (g : Curve.Balanced d) (t : d.levels*d.levels ≤ d.side)
    (prior : Fin d.capacity → Option (ℕ × ℕ))
    (A : Fin d.capacity → Fin d.capacity → K) (μ : List _) (T : Type) :
    callWith 3 + ((stock v prior).events.length +
      untouched v.boardZone μ (v.pilot g t).body) + localOps 6 1 10 ≤
      (Hardware.warmup A μ (v.pilot g t) T).cost := by
  have u := reset_bound A μ T (v.pilot g t).body rfl d.side prior
  exact Nat.add_le_add_right (Nat.add_le_add_left u (callWith 3)) (localOps 6 1 10)

theorem terminal (v : Face d D K) (g : Curve.Balanced d) (t : d.levels*d.levels ≤ d.side)
    (prior : Fin d.capacity → Option (ℕ × ℕ)) {T : Type}
    (left right : Space d.capacity K) (b : Option (Bid T (Fin d.capacity) K)) :
    Within (dispatch (v.pilot g t).base (stock v prior).value left right b)
      ((bidsMeter T (v.pilot g t).base v.boardZone.plan.row).look b) :=
  dispatch_ok _ _ _ _ (stocked v g t prior) b

end

end
end FastLDMI.PageAudit
