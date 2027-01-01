import FastLDMI.TagSteps.Ledger
import FastLDMI.TagSteps.Address

/-! Composition with the original entry. The mapped and inherited readers use guarded rows, and the direct reader handles a dense matrix. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable [DecidableEq W] [DecidableEq I] {g : W → I}

omit [DecidableEq W] in
theorem contact_nominal (B : Matrix W W K) (i j : Option W) :
    (Tag.contact B i j).cost = 32 := by
  cases i <;> cases j <;> rfl

theorem entry_nominal (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (B : Matrix W W K) (x y : Tag g T) :
    (Tag.entry a E F B x y).cost = 92 := by
  change (Tag.contact B (Tag.stop a x) (Tag.stop a y)).cost + 60 = 92
  rw [contact_nominal]

theorem complete_refines {U : Type} (a : Heads g) (E : Matrix T T K)
    (F : Matrix T W K) (B : Matrix W W K) (x y : Tag g T) (c : Cell U V K)
    (h : Refines c.result (Tag.contact B (Tag.stop a x) (Tag.stop a y))) :
    Refines (complete E F (decode a x) (decode a y) c).result
      (Tag.entry a E F B x y) := by
  constructor
  · rw [complete_value,show c.value = _ from h.1]
    cases x <;> cases y <;> rfl
  exact (complete_bound a E F x y c).trans (Nat.add_le_add_right h.2 60)

def directEntry (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (B : Matrix W W K) (x y : Tag g T) : Ledger g W W T K :=
  let l := decode (K:=K) a x
  let r := decode (K:=K) a y
  complete E F l r (direct B l.value.seat r.value.seat)

theorem direct_entry (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (B : Matrix W W K) (x y : Tag g T) :
    Refines (directEntry a E F B x y).result (Tag.entry a E F B x y) := by
  apply complete_refines
  rw [decode_stop,decode_stop]
  exact direct_bound ..

def pricedEntry (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (e : W → V) (q : V → ℤ) (rows : V → GuardRows.Line V K)
    (x y : Tag g T) : Ledger g W V T K :=
  let l := decode (K:=K) a x
  let r := decode (K:=K) a y
  complete E F l r (gated e q rows l.value.seat r.value.seat)

theorem priced_entry (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (s : Tier.Traverse.Entry V K) (e : W → V) (rows : V → GuardRows.Line V K)
    (h : GuardRows.view rows = s.item.low.B) (x y : Tag g T) :
    Refines (pricedEntry a E F e s.item.low.q rows x y).result
      (Tag.entry a E F (DTree.crossed s e) x y) := by
  apply complete_refines
  rw [decode_stop,decode_stop]
  exact crossed_bound s e rows h _ _

def rawEntry (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (q : V → ℤ) (rows : V → GuardRows.Line V K)
    (x y : Tag g T) (i j : Option V) : Ledger g V V T K :=
  complete E F (decode a x) (decode a y) (raw q rows i j)

theorem raw_entry (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (s : Tier.Traverse.Entry V K) (e : W → V) (rows : V → GuardRows.Line V K)
    (h : GuardRows.view rows = s.item.low.B) (x y : Tag g T) {i j : Option V}
    (hi : Position e (Tag.stop a x) i) (hj : Position e (Tag.stop a y) j) :
    Refines (rawEntry a E F s.item.low.q rows x y i j).result
      (Tag.entry a E F (DTree.crossed s e) x y) :=
  complete_refines a E F _ x y _ (raw_crossed s e rows h hi hj)

end
end FastLDMI.TagSteps

/-! Branch-independent upper bounds for the three entry paths. The inherited path never pays for an address lookup. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable [DecidableEq W] [DecidableEq I] {g : W → I}

omit [DecidableEq W] in
theorem direct_cost (B : Matrix W W K) (i j : Option W) :
    (direct B i j).result.cost ≤ 13 := by
  cases i with
  | none => exact show 3 ≤ 13 by decide
  | some i =>
    cases j with
    | none => exact show 6 ≤ 13 by decide
    | some j => exact show 13 ≤ 13 by decide

omit [DecidableEq W] in
theorem gated_cost (e : W → V) (q : V → ℤ) (r : V → GuardRows.Line V K)
    (i j : Option W) : (gated e q r i j).result.cost ≤ 32 := by
  cases i with
  | none => exact show 3 ≤ 32 by decide
  | some i =>
    cases j with
    | none => exact show 6 ≤ 32 by decide
    | some j =>
      rw [gated_present]
      split
      · exact le_rfl
      exact show 26 ≤ 32 by decide

theorem raw_cost (q : V → ℤ) (r : V → GuardRows.Line V K)
    (i j : Option V) : (raw q r i j).result.cost ≤ 24 := by
  cases i with
  | none => exact show 3 ≤ 24 by decide
  | some i =>
    cases j with
    | none => exact show 6 ≤ 24 by decide
    | some j =>
      rw [raw_present]
      split
      · exact le_rfl
      exact show 18 ≤ 24 by decide

theorem direct_entry_cost (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (B : Matrix W W K) (x y : Tag g T) :
    (directEntry a E F B x y).result.cost ≤ 73 :=
  (complete_bound a E F x y _).trans (Nat.add_le_add_right (direct_cost B _ _) 60)

theorem priced_entry_cost (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (e : W → V) (q : V → ℤ) (r : V → GuardRows.Line V K) (x y : Tag g T) :
    (pricedEntry a E F e q r x y).result.cost ≤ 92 :=
  (complete_bound a E F x y _).trans (Nat.add_le_add_right (gated_cost e q r _ _) 60)

theorem raw_entry_cost (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (q : V → ℤ) (r : V → GuardRows.Line V K) (x y : Tag g T) (i j : Option V) :
    (rawEntry a E F q r x y i j).result.cost ≤ 84 :=
  (complete_bound a E F x y _).trans (Nat.add_le_add_right (raw_cost q r i j) 60)

end
end FastLDMI.TagSteps
