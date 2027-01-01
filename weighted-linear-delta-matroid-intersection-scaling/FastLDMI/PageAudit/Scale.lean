import FastLDMI.PageAudit.Bid
import FastLDMI.Blocking.Pipe.Tier.LiteSupply
import FastLDMI.Blocking.Pipe.Tier.LiteHandle

namespace FastLDMI.PageAudit
open LDMI Steps
open Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Spool
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Lite.PeakAudit Control
open Arithmetic.Trigger

noncomputable section
variable {n k : ℕ} {K : Type} [Field K] [DecidableEq K]

/-! The numerical service has already deposited the requested columns into its table. Each
step takes the next column handle, packs that flat row and overwrites one inbox entry. -/

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
variable (a : Lite.Layout (Fin n) q) (l : List (Inventory n)) (old : Space n K)
variable (read : Fin n → Fin n → K)

def file : List (Fin n) → Station.Inbox (Fin n) K → Evaluation (Station.Inbox (Fin n) K)
  | [], m => ⟨m,[.branch,.load,.store,.jump]⟩
  | i::is, m =>
    let p := pack a.area (read i) old l
    let z := file is (Function.update m i (some p.value))
    ⟨z.value,[.branch,.load,.load,.fetch,.load,.load,.load,.store,.store,.store,.jump] ++
      p.events ++ [.allocate,.load,.store,.store,.load,.load,.load,.load,.load,
        .store,.store,.store,.store,.store,.jump] ++ z.events ++ [.load,.store,.jump]⟩

def Aligned (s : Domain (Fin n)) (x y : Station.Inbox (Fin n) K) :=
  ∀ i, Option.Rel (Same s) (x i) (y i)

theorem file_ok (h : Ordered a.area a.area.levels l)
    (is : List (Fin n)) (m r : Station.Inbox (Fin n) K) (e : Aligned a.area m r) :
    let x := file a l old read is m
    let y := Station.file a (numericOrder n) read is r
    Aligned a.area x.value y.value ∧ x.events.length ≤ y.cost := by
  induction is generalizing m r with
  | nil => exact ⟨e,le_rfl⟩
  | cons i is ih =>
    have p := pack_value a.valid h (read i) old
    have c := pack_cost a.valid (levels a) h (read i) old
    have v := ih (Function.update m i (some (pack a.area (read i) old l).value))
      (Function.update r i (some (Row.pack (numericOrder n) a.area (read i)).value)) (by
        intro j
        by_cases ij : j = i
        · subst j
          rw [Function.update_self,Function.update_self]
          exact .some p
        rw [Function.update_of_ne ij,Function.update_of_ne ij]
        exact e j)
    refine ⟨v.1,?_⟩
    have b := v.2
    simp only [file,Station.file,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 3 + 1 + 7 + _ + 1 + 3 + 11 + _ + 3
    omega

/-! Substitution at the numerical port. Both bills refer to the same supplier output and
request, before the next ledger entry is processed. -/

section

variable {X D V W : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
variable (a : Lite.Layout (Fin n) q) (l : List (Inventory n)) (old : Space n K)

theorem serve_ok (h : Ordered a.area a.area.levels l)
    (s : Numeric.Service n V W K) (r : Request (Fin n) D) (y : Numeric.Table n K)
    (m u : Station.Inbox (Fin n) K) (e : Aligned a.area m u) :
    let t := s.supply r y
    let p := file a l old t.value r.columns m
    let z := (Hardware.Port.numeric a (numericOrder n) D s).serve r y u
    t = z.1 ∧ Aligned a.area p.value z.2.value ∧
      t.cost + p.events.length ≤ z.1.cost + z.2.cost := by
  have g := file_ok a l old (s.supply r y).value h r.columns m u e
  exact ⟨rfl,g.1,Nat.add_le_add_left g.2 (s.supply r y).cost⟩

end

/-! An installed stage takes existing handles as inputs and returns a handle for reuse.
The reference rows occur only in the proof. -/

section

variable {X : Type} [LinearOrder X] {w : Scalar.Zone (Fin n) X K} {q : Room w.plan.slot}
variable (b : Lite.Stage w q) (l : List (Inventory n)) (tmp : Fin n → K)
  (old : Space n K) (p r : Lite.Row (Fin n) K) (z : K)

def scale : Evaluation (Lite.Row (Fin n) K) :=
  let u := blendRows b.area l tmp old p r z
  ⟨u.value,[.load,.load,.load,.load,.load,.store,.store,.store,.store,.store,.jump] ++
    u.events ++ [.load,.store,.jump]⟩

theorem scale_ok [Fintype X] (o : w.plan.row = numericOrder n) (h : Ordered b.area b.area.levels l)
    {x y : Fin n → K} (hp : Same b.area p (Row.ofRow b.area x))
    (hr : Same b.area r (Row.ofRow b.area y)) :
    let u := scale b l tmp old p r z
    let d := b.applyScale x y z
    Same b.area u.value (Row.ofRow b.area d.value) ∧
      Row.read b.area u.value = d.value ∧ u.events.length ≤ d.cost := by
  have v := blend_ok b.valid (levels b.toLayout) h tmp old p r z
  have a : Same b.area (blendRows b.area l tmp old p r z).value
      (Row.ofRow b.area (b.applyScale x y z).value) := by
    rw [b.scale_kept,o]
    by_cases e : z = 0
    · simp only [blendRows,Row.blend,if_pos e]
      exact hr
    have t := v.1
    simp only [Row.blend,if_neg e,same_read b.valid hp,same_read b.valid hr] at t ⊢
    exact t
  refine ⟨a,(same_read b.valid a).trans (Row.read_ok b.valid _),?_⟩
  have t := v.2
  simp only [scale,Lite.Stage.applyScale,o,List.length_append,List.length_cons,List.length_nil]
  change _ ≤ 11 + _ + 3
  by_cases e : z = 0
  · simp only [Row.blend,if_pos e] at t ⊢
    change _ ≤ 4 at t
    change _ ≤ 11 + 4 + 3
    omega
  simp only [Row.blend,if_neg e,same_read b.valid hp,same_read b.valid hr] at t ⊢
  omega

end

end
end FastLDMI.PageAudit
