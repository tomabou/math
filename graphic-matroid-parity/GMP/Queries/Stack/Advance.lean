import GMP.Queries.Stack.Runs

/-!
# Complete transitions, both at a boundary and in the interior
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Guide)
open Keys (Bit)

variable {A Z Y S I : Type} {a d c i j r e : ℕ} {D : Code A Z Y a d}
  {H : Device (Item A) S Z I} {rate : ℕ → ℕ}
  {k k' : Terms} {E : Bridge.Config} {g g' : Guide A d}
  {z z' : Z} {P : Item A → Prop} {h l : Status (Item A) S} {f : Fee}

theorem at_boundary (old : Runs (attach D H) (status D E g k r h) z P)
    (fresh : Runs (attach D H) (status D E g' k' r l) z' P)
    (eq : h.dormant = l.dormant)
    (out : (D.boundary z).1 = (z,true)) (tm : (D.boundary z).2 ≤ c)
    (move : (D.shift z).1 = z') (work : (D.shift z).2 ≤ e) :
    Advances (attach D H) (status D E g k r h) (status D E g' k' r l) z z' P
      ((replacement (costs E a d r k h.cost).retire
        (costs E a d r k' l.cost).wake e).plus (c+2)) := by
  have step := renew_spec old fresh rfl (same_dormant eq) move work
  unfold Advances
  apply switch_spec out tm
  · exact fun _ => step
  · simp

theorem interior (w : Works (viewTest D.test) rate) (pos : 0 < E.F)
    (old : Runs H h z P) (size : h.M = E.capacity a)
    (out : (D.boundary z).1 = (z,false)) (tm : (D.boundary z).2 ≤ c)
    (issue : Issued D.cuts z g g' i j)
    (price : Bridge.debit a (rate E.h) h.cost.update k.bypass+9 ≤ k.budget)
    (same : k'.budget = k.budget) (pay : k'.bypass+f.each ≤ k.bypass)
    (step : Advances H h l z z' P f) :
    Advances (attach D H) (status D E g k (rate E.h) h)
      (status D E g' k' (rate E.h) l) z z' P
      ((nextFee E.h i j (E.limit a) f).plus (c+2)) := by
  have act := old.update
  unfold Advances at step ⊢
  rw [size] at act step
  have adv := (delta_spec w pos D.blank act price issue step pay).keep
  apply switch_spec out tm
  · simp
  · intro _
    simp only [Status.on,status,same]
    exact adv

end GMP.Queries.Stack
