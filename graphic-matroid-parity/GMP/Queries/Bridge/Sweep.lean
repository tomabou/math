import GMP.Queries.Bridge.Through
import GMP.Queries.Ordered.Window

/-!
# Evacuation of a contiguous group of records

An entry in the sorted directory points to one original slot.
Repeats in the same range and visits after a slot has been
recycled are both harmless.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)
open Ordered (Table record count)

variable {A B S Y : Type} {d c k u : ℕ} {C : Config}
  {V : Multiset (Edge A B)} {x : Multiset (Row A)}
  {t : Test d A B Y} {rate : ℕ → ℕ} {s : Data d A B S}
  {R : Account (Row A) S} {p : Handler (Row A) S}

abbrev ListScan := (ℕ × ℕ) × Table

def visit {T : Type} (act : T × ℕ → Run T) (i : ℕ) (z : ListScan × T) :=
  Cost.bind (Cost.add z.1.1.1 i) fun j =>
  Cost.bind (Ordered.get (z.1.2,j)) fun e =>
  frame act (z.1,z.2,e.2)

def sweep {T : Type} (act : T × ℕ → Run T) (z : ListScan × T) :=
  loop z.1.1.2 (visit act) z

def remaining (a : Table) (j : ℕ) (V : Multiset (Edge A B)) : ℕ → Multiset (Edge A B)
  | 0 => V
  | n+1 => dropSlot (remaining a j V n) (record a (j+n)).2

theorem sweep_checked {T : Type} {act : T × ℕ → Run T} (h : Checked Bit act) :
    Checked Bit (sweep act) := by certify_cost [Ordered.get_expr]

theorem remaining_le (a : Table) (j n : ℕ) : remaining a j V n ≤ V := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (Multiset.filter_le _ _).trans ih

theorem remaining_avoids {a : Table} {j n : ℕ} {r : Edge A B}
    (m : r ∈ remaining a j V n) (i : ℕ) (hi : i < n) : r.1 ≠ (record a (j+i)).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨old,ne⟩ := Multiset.mem_filter.mp m
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with le|eq
    · exact ih old le
    · exact eq.symm ▸ ne

theorem sweep_spec (w : Works (viewTest t) rate) (pos : 0 < C.F) (z : A × B)
    (h : Funded p (Legal (C.capacity d)) R c) (ok : C.Good V)
    (active : Live C d t V u R s x k) (l : Legal C.M x)
    (a : Table) (j n : ℕ) (slots : ∀ i < n, (record a (j+i)).2 < C.M) :
    let r := sweep (evacuate d t z p) (((j,n),a),s)
    r.1.1 = ((j,n),a) ∧ ∃ i, Live C d t (remaining a j V n) u R r.1.2 x i ∧
      r.2+i ≤ 1+n*(debit d (rate C.h) c u+9)+k := by
  have scan (m : ℕ) :
      let r := loop n (visit (evacuate d t z p)) (((j,m),a),s)
      r.1.1 = ((j,m),a) ∧ ∃ i, Live C d t (remaining a j V n) u R r.1.2 x i ∧
        r.2+i ≤ 1+n*(debit d (rate C.h) c u+9)+k := by
    induction n with
    | zero => exact ⟨rfl,k,active,by simp⟩
    | succ n ih =>
      let g := loop n (visit (evacuate d t z p)) (((j,m),a),s)
      obtain ⟨state,i,live,tm⟩ := ih (fun x hx => slots _ (by omega))
      change g.1.1 = ((j,m),a) at state
      change g.2+i ≤ 1+n*(debit d (rate C.h) c u+9)+k at tm
      obtain ⟨o,v,time⟩ := evacuate_spec w pos z h (ok.shrink (remaining_le a j n))
        live l _ (slots n (by omega))
      unfold g at state tm
      rw [loop_succ]
      simp only [visit,Cost.add,Cost.bind,state,Ordered.get_spec,frame,remaining]
      refine ⟨True.intro,o,v,?_⟩
      rw [Nat.succ_mul]
      omega
  exact scan n

end GMP.Queries.Bridge
