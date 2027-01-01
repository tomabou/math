import FastLDMI.Execution.Console.Output
import FastLDMI.Audit.CallTree.Boundary

/-!
# Persistent cache invariants at activity boundaries

A cache need not be present in a page. Once an extra packet is present,
its cache must satisfy the predicate even when the cache is empty.
The four rules concern the physical upper rack alone.
-/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.Carry
open Global Global.Action Numeric Numeric.Entry CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 250000

variable {T I K W : Type}

structure Policies (G : Cargo T I K → Prop) (p : Rack T I K) : Prop where
  boot : ∀ x y k, p.rebuild x y k → G y.2
  watch : ∀ a x y k, p.watch a x y k → G y.2.2
  refresh : ∀ l X g, G g → G (p.update l X g).val
  batch : ∀ a x y k, G x.2.2 → p.batch a x y k → G y.2.2

def Safe (G : Cargo T I K → Prop) (r : Runtime T I K W) :=
  ∀ e, r.extra = some e → G e.2

theorem absent {G : Cargo T I K → Prop} {r : Runtime T I K W}
    (h : r.extra = none) : Safe G r := by
  intro e w
  rw [h] at w
  cases w

theorem present {G : Cargo T I K → Prop} {r : Runtime T I K W}
    {e : Extra T I K} (h : r.extra = some e) (a : G e.2) : Safe G r := by
  intro f w
  obtain rfl := Option.some.inj (h.symm.trans w)
  exact a

def Good {m i : ℕ} (G : Cargo (Tips m i) (Fin i) K → Prop) :
    Console.Activity m i K → Prop
  | .one _ => True
  | .mount _ r => Safe G r
  | .tree r _ => Safe G r
  | .result r _ => Safe G r
  | .command _ r _ s => Safe G r ∧ Safe G s

/-! A postcondition on every result of the indicated action. -/

def After {X : Type} (a : Action X) (P : X → Prop) :=
  ∀ ⦃x t⦄, a x t → P x

variable {X Y : Type} {P : X → Prop}

theorem computed {p : Pulse X} (h : P p.val) : After (calcOn p) P := by
  rintro _ _ ⟨rfl,_⟩
  exact h

theorem continuation {a : Action Y} {f : Y → Action X}
    (h : ∀ y, After (f y) P) : After (chain a f) P := by
  rintro _ _ ⟨y,_,_,_,q,_⟩
  exact h y q

theorem returns {f : Y → Action X} {Z : Type} {p : Scaling.Task Z Y} {z : Pulse Z}
    (h : ∀ y t, p z.val y t → After (f y) P) : After (chain (Action.invoke p z) f) P := by
  rintro _ _ ⟨y,_,_,⟨u,w,_⟩,q,_⟩
  exact h y u w q

theorem either {b : Bool} {u v : Action X} (a : After u P)
    (d : After v P) : After (branch b u v) P := by
  rintro _ _ ⟨_,e,_⟩
  split at e
  · exact a e
  · exact d e

theorem decoded {z : Option Y} {f : Y → Action X}
    (h : ∀ y, z = some y → After (f y) P) : After (decode z f) P := by
  rintro _ _ ⟨_,e,_⟩
  cases z with
  | none => exact False.elim e
  | some y => exact h y rfl e


end
end FastLDMI.Audit.Carry
