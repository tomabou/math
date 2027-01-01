import FastLDMI.GuardRows.Gated
import FastLDMI.DTree.Tag

/-! Scalar cells carry their actual operands. The instruction set contains table reads, scalar arithmetic and local transfers. No instruction accepts a numerical charge. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open scoped Matrix
noncomputable section

variable {W V I T K : Type}

def Refines {A : Type} (x y : MM.Result A) := x.value = y.value ∧ x.cost ≤ y.cost

inductive CellOp (W V K : Type) : Type → Type where
  | remap (e : W → V) (i : W) : CellOp W V K V
  | price (q : V → ℤ) (i : V) : CellOp W V K ℤ
  | add (x y : ℤ) : CellOp W V K ℤ
  | test (x : ℤ) : CellOp W V K Bool
  | row (r : V → GuardRows.Line V K) (i : V) : CellOp W V K (GuardRows.Line V K)
  | bit (p : V → Bool) (j : V) : CellOp W V K Bool
  | entry (i : V) (p : V → K) (j : V) : CellOp W V K K
  | dense (B : Matrix W W K) (i j : W) : CellOp W V K K
  | zero : CellOp W V K K

def CellOp.eval [Field K] : {A : Type} → CellOp W V K A → A
  | _,.remap e i => e i
  | _,.price q i => q i
  | _,.add x y => x+y
  | _,.test x => decide (x = 0)
  | _,.row r i => r i
  | _,.bit p j => p j
  | _,.entry _ p j => p j
  | _,.dense B i j => B i j
  | _,.zero => 0

def CellOp.events : {A : Type} → CellOp W V K A → List Steps.Event
  | _,.remap .. | _,.price .. => [.load,.load,.index,.fetch]
  | _,.add .. => [.arithmetic]
  | _,.test .. => [.compare]
  | _,.row .. | _,.bit .. | _,.entry .. => [.fetch]
  | _,.dense .. => [.load,.load,.load,.index,.fetch,.index,.fetch]
  | _,.zero => [.literal]

inductive CellStep (W V K : Type) : Type 1 where
  | op {A : Type} (a : CellOp W V K A)
  | tag (i : Option W)
  | pull (i : W)
  | branch (b : Bool)
  | call
  | mask (row : GuardRows.Line V K)
  | values (row : GuardRows.Line V K)
  | save (z : K)

def CellStep.events : CellStep W V K → List Steps.Event
  | .op a => a.events
  | .tag _ => [.tag]
  | .pull _ | .mask _ | .values _ => [.load]
  | .branch _ => [.branch]
  | .call => [.jump]
  | .save _ => [.store]

def address : CellStep W V K → Option (V × V)
  | .op (.entry i _ j) => some (i,j)
  | _ => none

structure Cell (W V K : Type) where
  value : K
  log : List (CellStep W V K)

def Cell.events (t : Cell W V K) := t.log.flatMap CellStep.events
def Cell.result (t : Cell W V K) := MM.Result.mk t.value t.events.length
def Cell.entries (t : Cell W V K) := t.log.filterMap address

theorem contact_price : Tag.contactSteps = 32 := rfl

end
end FastLDMI.TagSteps

/-! Open the addressed row, test the selected guard bit and use the data pointer only on success. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]

def touch (r : V → GuardRows.Line V K) (i j : V) : Cell W V K :=
  let row : CellOp W V K _ := .row r i
  let line := row.eval
  let bit : CellOp W V K _ := .bit line.enabled j
  let enabled := bit.eval
  let s : List (CellStep W V K) :=
    [.call,.op row,.mask line,.op bit,.branch enabled]
  if enabled then
    let x : CellOp W V K _ := .entry i line.entries j
    ⟨x.eval,s ++ [.values line,.op x]⟩
  else
    let x : CellOp W V K _ := .zero
    let v := x.eval
    ⟨v,s ++ [.op x,.save v]⟩

theorem touch_events (r : V → GuardRows.Line V K) (i j : V) :
    (touch (W:=W) r i j).events = .jump :: (GuardRows.lookup r i j).events := by
  simp only [touch,CellOp.eval,GuardRows.lookup]
  split <;> rfl

theorem touch_exact (r : V → GuardRows.Line V K) (i j : V) :
    (touch (W:=W) r i j).result =
      ⟨(GuardRows.read r i j).val,(GuardRows.read r i j).time⟩ := by
  simp only [Cell.result,touch_events,GuardRows.read,Pulse.invoke]
  simp only [touch,CellOp.eval,GuardRows.lookup]
  split <;> rfl

theorem touch_cell (r : V → GuardRows.Line V K) (i j : V) :
    (touch (W:=W) r i j).result = ⟨GuardRows.view r i j,7⟩ := by
  rw [touch_exact,(GuardRows.read_ok r i j).1,(GuardRows.read_ok r i j).2]

theorem touch_reads (r : V → GuardRows.Line V K) (i j : V) :
    (touch (W:=W) r i j).entries =
      if (r i).enabled j then [(i,j)] else [] := by
  simp only [touch,CellOp.eval]
  split <;> rfl

end
end FastLDMI.TagSteps

/-! Both successful option tests precede the two address reads and the two prices. Only a zero sum opens the row. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]

def prepend (l : List (CellStep W V K)) (p : Cell W V K) : Cell W V K :=
  ⟨p.value,l ++ p.log⟩

omit [Field K] in
theorem prepend_count (l : List (CellStep W V K)) (p : Cell W V K) :
    (prepend l p).result =
      ⟨p.result.value,(l.flatMap CellStep.events).length+p.result.cost⟩ := by
  simp only [prepend,Cell.result,Cell.events,List.flatMap_append,List.length_append]

omit [Field K] in
theorem prepend_reads (l : List (CellStep W V K)) (p : Cell W V K) :
    (prepend l p).entries = l.filterMap address ++ p.entries := by
  simp only [prepend,Cell.entries,List.filterMap_append]

def zero : Cell W V K :=
  let z : CellOp W V K _ := .zero
  ⟨z.eval,[.op z]⟩

def options : Option W → Option W → List (CellStep W V K)
  | none,_ => [.tag none,.branch false]
  | some i,none => [.tag (some i),.branch true,.pull i,.tag none,.branch false]
  | some i,some j =>
    [.tag (some i),.branch true,.pull i,.tag (some j),.branch true,.pull j]

structure Gate (W V K : Type) where
  first : V
  second : V
  active : Bool
  log : List (CellStep W V K)

def check (e : W → V) (q : V → ℤ) (i j : W) : Gate W V K :=
  let x : CellOp W V K _ := .remap e i
  let y : CellOp W V K _ := .remap e j
  let left := x.eval
  let right := y.eval
  let p : CellOp W V K _ := .price q left
  let r : CellOp W V K _ := .price q right
  let s : CellOp W V K _ := .add p.eval r.eval
  let z : CellOp W V K _ := .test s.eval
  let active := z.eval
  ⟨left,right,active,[.op x,.op y,.op p,.op r,.op s,.op z,.branch active]⟩

theorem check_ticks (e : W → V) (q : V → ℤ) (i j : W) :
    ((check (K:=K) e q i j).log.flatMap CellStep.events).length = 19 := rfl

theorem check_active (e : W → V) (q : V → ℤ) (i j : W) :
    (check (K:=K) e q i j).active = true ↔ q (e i) + q (e j) = 0 := by
  simp only [check,CellOp.eval,decide_eq_true_eq]

def gated (e : W → V) (q : V → ℤ) (r : V → GuardRows.Line V K)
    (i j : Option W) : Cell W V K :=
  prepend (options i j) (match i,j with
    | some i,some j =>
      let h := check (K:=K) e q i j
      prepend h.log (if h.active then touch r h.first h.second else zero)
    | _,_ => zero)

def direct (B : Matrix W W K) (i j : Option W) : Cell W W K :=
  prepend (options i j) (match i,j with
    | some i,some j =>
      let a : CellOp W W K _ := .dense B i j
      ⟨a.eval,[.op a]⟩
    | _,_ => zero)

end
end FastLDMI.TagSteps

/-! The nominal contact clock is 32. Only a successful price comparison opens the row. A false guard terminates before reading any data cell. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]

theorem gated_present (e : W → V) (q : V → ℤ) (r : V → GuardRows.Line V K)
    (i j : W) :
    (gated e q r (some i) (some j)).result =
      if q (e i) + q (e j) = 0 then ⟨GuardRows.view r (e i) (e j),32⟩ else ⟨0,26⟩ := by
  simp only [gated,prepend_count,check_ticks,check_active]
  split
  · rw [touch_cell]
    rfl
  rfl

theorem gated_reads (e : W → V) (q : V → ℤ) (r : V → GuardRows.Line V K)
    (i j : W) :
    (gated e q r (some i) (some j)).entries =
      if q (e i) + q (e j) = 0 then
        if (r (e i)).enabled (e j) then [(e i,e j)] else []
      else [] := by
  simp only [gated,prepend_reads,check_active]
  split
  · rw [touch_reads]
    rfl
  rfl

theorem absent (e : W → V) (q : V → ℤ) (r : V → GuardRows.Line V K)
    (i : W) (j : Option W) :
    (gated e q r none j).result = ⟨0,3⟩ ∧
    (gated e q r (some i) none).result = ⟨0,6⟩ ∧
    (gated e q r none j).entries = [] ∧
    (gated e q r (some i) none).entries = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem gated_bound (e : W → V) (q : V → ℤ) (r : V → GuardRows.Line V K)
    (i j : Option W) :
    Refines (gated e q r i j).result (Tag.gated e q (GuardRows.view r) i j) := by
  cases i with
  | none => exact ⟨rfl,show 3 ≤ 32 by decide⟩
  | some i =>
    cases j with
    | none => exact ⟨rfl,show 6 ≤ 32 by decide⟩
    | some j =>
      simp only [Refines,gated_present,Tag.gated,contact_price]
      split
      · exact ⟨rfl,show 32 ≤ 32 by decide⟩
      exact ⟨rfl,show 26 ≤ 32 by decide⟩

theorem direct_bound (B : Matrix W W K) (i j : Option W) :
    Refines (direct B i j).result (Tag.contact B i j) := by
  cases i with
  | none => exact ⟨rfl,show 3 ≤ 32 by decide⟩
  | some i =>
    cases j with
    | none => exact ⟨rfl,show 6 ≤ 32 by decide⟩
    | some j => exact ⟨rfl,show 13 ≤ 32 by decide⟩

theorem crossed_bound (s : Tier.Traverse.Entry V K) (e : W → V)
    (r : V → GuardRows.Line V K) (h : GuardRows.view r = s.item.low.B)
    (i j : Option W) :
    Refines (gated e s.item.low.q r i j).result
      (Tag.contact (DTree.crossed s e) i j) := by
  rw [← GuardRows.crossed_contact s e r h,GuardRows.gated_eq]
  exact gated_bound ..

end
end FastLDMI.TagSteps
