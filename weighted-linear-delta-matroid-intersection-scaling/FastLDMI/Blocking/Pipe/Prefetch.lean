import FastLDMI.Blocking.Pipe.RelayCargo

/-! A release stage performs one column request for each address obtained from its incoming record. A burst cannot release that record before those values are delivered. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

def prefetch (μ : A → Option I) : Driver I A A (Option A)
  | none => .need some
  | some x => .give (ink μ x) none

def prefee (μ : A → Option I) (xs : List A) : Bill I :=
  ⟨2*xs.length,0,demands μ xs⟩

theorem prefee_cons (μ : A → Option I) (x : A) (xs : List A) :
    prefee μ (x::xs) = Bill.tick.join ((ink μ x).bill.join (prefee μ xs)) := by
  simp only [prefee,ink_columns,Bill.join,Bill.tick,Pulse.bill,ink,empty_union,List.length_cons]
  congr 1;omega

theorem prefetch_row (μ : A → Option I) (z : win = true → xs ≠ []) :
    Row (prefetch μ) none xs xs win (prefee μ xs) := by
  induction xs with
  | nil =>
    cases win with
    | false => exact .wait rfl
    | true => exact (z rfl rfl).elim
  | cons x xs ih =>
    rw [prefee_cons]
    refine .take (f:=some) rfl ?_
    by_cases e : win = true ∧ xs = []
    · obtain ⟨rfl,rfl⟩ := e
      rw [show prefee μ [] = .empty from rfl,Bill.join_empty]
      exact Row.hit (e:=ink μ x) (t:=none) rfl rfl
    exact Row.give (e:=ink μ x) rfl (ih (fun l r => e ⟨l,r⟩))

theorem demands_subset {μ : A → Option I}
    (z : ∀ x ∈ xs, ∀ i, μ x = some i → i ∈ C) :
    demands μ xs ⊆ C := by
  intro i m
  obtain ⟨x,k,e⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
  exact z x k i e

theorem Row.out_length (h : Row p s xs ys win a) : ys.length ≤ a.ticks := by
  induction h with
  | wait => exact le_rfl
  | take _ _ ih => exact ih.trans (Nat.le_add_left _ _)
  | @give s e t xs ys win a h r ih =>
    simp only [List.length_append]
    exact Nat.add_le_add (by cases e.message <;> simp [Pulse.bill]) ih
  | hit => exact le_rfl

end FastLDMI.Blocking.Route.Pipe.Spool
