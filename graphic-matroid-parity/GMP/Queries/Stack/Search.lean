import GMP.Queries.Stack.Borrow

/-!
# A query through a layer

Use the same reader and environment for the current layer and
its child. No query changes a pool or the reserve.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Node Guide Active Tuple)
open Keys (Bit)

variable {A S Z Y I : Type} {a d b u c j : ℕ} {z : Z} {P : Item A → Prop}
  {E : Bridge.Config} {t : Anchor.Test a d A Y} {rate : ℕ → ℕ}
  {g : Guide A d} {reader : Reader Z (Item A)} {R : Cache (Item A) S}
  {query : Machine S Z (Item A) I} {r : Item A → Bit} {y : Y} {i : I}
  {test : ℕ → Item A × Tuple (d+1) → Y → Bit}

def Evaluates (reader : Reader Z (Item A)) (z : Z) (P : Item A → Prop)
    (r : Item A → Bit) (c : ℕ) :=
  ∀ x, P x → let v := reader (z,x)
             v.1.1 = z ∧ (v.1.2 = true ↔ r x ≠ 0) ∧ v.2 ≤ c

theorem search_spec (w : Works (viewTest t) rate) (pos : 0 < E.F)
    (cover : E.N ≤ E.F^a) (reports : Net.reports a t test)
    (ok : g.answers P r (fun e => test E.h e y)) (check : Evaluates reader z P r c)
    (child : Responsive query (E.capacity a) z P R i r j)
    (blank : A) (b u : ℕ) :
    Responsive (Stack.lookup (Anchor.ask blank a d t reader query)) E.M z P
      (Pool.Buffered E.M (Active E t g b u R)) (y,i) r (Bridge.queryCost a (rate E.h) c j) := by
  apply Responsive.lookup
  intro s x k start l on
  exact start.ask l w pos cover reports on ok (fun a ha => check _ (on a ha))
    (fun p k h lv sub => child _ _ _ h lv (fun f m => on f (sub f m))) blank

end GMP.Queries.Stack
