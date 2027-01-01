import FastLDMI.TagSteps.Contact
import FastLDMI.DTree.Stem

/-! The inherited address of a part is the public address of its underlying element. No address map or recursive descent is evaluated by the physical reader. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]

def Position (e : W → V) (i : Option W) (p : Option V) : Prop :=
  p = i.map e

theorem position_root (i : Option V) : Position id i i := by
  cases i <;> rfl

theorem position_below (e : W → V) (g : W → I) (j : I)
    (i : Option (Part g j)) (p : Option V) :
    Position e (i.map Subtype.val) p ↔ Position (DTree.below e g j) i p := by
  cases i <;> rfl

def rawCheck (q : V → ℤ) (i j : V) : Gate V V K :=
  let p : CellOp V V K _ := .price q i
  let r : CellOp V V K _ := .price q j
  let s : CellOp V V K _ := .add p.eval r.eval
  let z : CellOp V V K _ := .test s.eval
  let active := z.eval
  ⟨i,j,active,[.op p,.op r,.op s,.op z,.branch active]⟩

theorem raw_ticks (q : V → ℤ) (i j : V) :
    ((rawCheck (K:=K) q i j).log.flatMap CellStep.events).length = 11 := rfl

theorem raw_active (q : V → ℤ) (i j : V) :
    (rawCheck (K:=K) q i j).active = true ↔ q i + q j = 0 := by
  simp only [rawCheck,CellOp.eval,decide_eq_true_eq]

def raw (q : V → ℤ) (r : V → GuardRows.Line V K) (i j : Option V) : Cell V V K :=
  prepend (options i j) (match i,j with
    | some i,some j =>
      let h := rawCheck (K:=K) q i j
      prepend h.log (if h.active then touch r i j else zero)
    | _,_ => zero)

theorem raw_present (q : V → ℤ) (r : V → GuardRows.Line V K) (i j : V) :
    (raw q r (some i) (some j)).result =
      if q i + q j = 0 then ⟨GuardRows.view r i j,24⟩ else ⟨0,18⟩ := by
  simp only [raw,prepend_count,raw_ticks,raw_active]
  split
  · rw [touch_cell]
    rfl
  rfl

theorem raw_refines (e : W → V) (q : V → ℤ) (r : V → GuardRows.Line V K)
    {i j : Option W} {x y : Option V} (hx : Position e i x) (hy : Position e j y) :
    Refines (raw q r x y).result (gated e q r i j).result := by
  unfold Position at hx hy
  subst x y
  cases i with
  | none => exact ⟨rfl,le_rfl⟩
  | some i =>
    cases j with
    | none => exact ⟨rfl,le_rfl⟩
    | some j =>
      simp only [Refines,Option.map_some,raw_present,gated_present]
      split
      · exact ⟨rfl,show 24 ≤ 32 by decide⟩
      exact ⟨rfl,show 18 ≤ 26 by decide⟩

theorem Refines.trans {A : Type} {x y z : MM.Result A}
    (h : Refines x y) (k : Refines y z) : Refines x z :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem raw_crossed (s : Tier.Traverse.Entry V K) (e : W → V)
    (r : V → GuardRows.Line V K) (h : GuardRows.view r = s.item.low.B)
    {i j : Option W} {x y : Option V} (hx : Position e i x) (hy : Position e j y) :
    Refines (raw s.item.low.q r x y).result (Tag.contact (DTree.crossed s e) i j) :=
  (raw_refines e _ r hx hy).trans (crossed_bound s e r h i j)

end
end FastLDMI.TagSteps

/-! The price loads occur in left-to-right order. Missing endpoints trigger neither price loads nor a matrix load. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]

def priceAddress : CellStep W V K → Option V
  | .op (.price _ i) => some i
  | _ => none

def Cell.prices (t : Cell W V K) := t.log.filterMap priceAddress

omit [Field K] in
theorem prepend_prices (l : List (CellStep W V K)) (p : Cell W V K) :
    (prepend l p).prices = l.filterMap priceAddress ++ p.prices := by
  simp only [prepend,Cell.prices,List.filterMap_append]

theorem touch_prices (r : V → GuardRows.Line V K) (i j : V) :
    (touch (W:=W) r i j).prices = [] := by
  simp only [touch,CellOp.eval]
  split <;> rfl

theorem gated_prices (e : W → V) (q : V → ℤ) (r : V → GuardRows.Line V K)
    (i j : Option W) :
    (gated e q r i j).prices =
      match i,j with
      | some x,some y => [e x,e y]
      | _,_ => [] := by
  cases i <;> cases j <;> try rfl
  simp only [gated,prepend_prices]
  split
  · rw [touch_prices]
    rfl
  rfl

theorem raw_prices (q : V → ℤ) (r : V → GuardRows.Line V K) (i j : Option V) :
    (raw q r i j).prices =
      match i,j with
      | some x,some y => [x,y]
      | _,_ => [] := by
  cases i <;> cases j <;> try rfl
  simp only [raw,prepend_prices]
  split
  · rw [touch_prices]
    rfl
  rfl

theorem raw_reads (q : V → ℤ) (r : V → GuardRows.Line V K) (i j : Option V) :
    (raw q r i j).entries =
      match i,j with
      | some x,some y =>
        if q x + q y = 0 then
          if (r x).enabled y then [(x,y)] else []
        else []
      | _,_ => [] := by
  cases i <;> cases j <;> try rfl
  simp only [raw,prepend_reads,raw_active]
  split
  · rw [touch_reads]
    rfl
  rfl

end
end FastLDMI.TagSteps
