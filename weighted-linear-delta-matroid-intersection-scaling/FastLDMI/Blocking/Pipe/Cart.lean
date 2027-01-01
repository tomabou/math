import FastLDMI.Blocking.Pipe.Capacity

/-! Each ordinary dispatch carries the column number requested by its producer. This lets the next stage limit all hard matrix reads to already delivered columns. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

abbrev Cargo (I O : Type) := O × Option I

def cart (p : Driver I A O S) : Driver I A (Cargo I O) S :=
  fun s => match p s with
  | .need f => .need f
  | .give e t => .give ⟨e.message.map (·,e.column),e.column,e.whole⟩ t

def manifest (μ : O → Option I) (ys : List O) := ys.map fun y => (y,μ y)

@[simp] theorem manifest_cons (μ : O → Option I) (y : O) (ys : List O) :
    manifest μ (y::ys) = (y,μ y) :: manifest μ ys := rfl

@[simp] theorem manifest_length (μ : O → Option I) (ys : List O) :
    (manifest μ ys).length = ys.length := List.length_map _

@[simp] theorem manifest_demands (μ : O → Option I) (ys : List O) :
    demands Prod.snd (manifest μ ys) = demands μ ys := by
  simp [manifest,demands,Function.comp_def]

theorem Print.cart {μ : O → Option I} (h : Print p μ s ys n t m) :
    Print (Spool.cart p) Prod.snd s (manifest μ ys) n t m := by
  induction h with
  | stop => exact .stop
  | @mark s t r y ys n m e _ ih => exact .mark (t:=t) (by rw [Spool.cart,e];rfl) ih
  | @unwind s t r ys n m e _ ih => exact .unwind (t:=t) (by rw [Spool.cart,e];rfl) ih

theorem Print.load {μ : O → Option I} (h : Print p μ s ys n t m) :
    ∃ a, Ride (Spool.cart p) s [] (manifest μ ys) t a ∧ a.columns = demands μ ys ∧
      a.full = 0 ∧ a.ticks + m ≤ n+3*ys.length := by
  simpa using h.cart.scatter

theorem Print.part {μ : O → Option I} (h : Print p μ s ys n t m)
    (e : zs <+: ys) (q : zs ≠ []) :
    ∃ a, Row (Spool.cart p) s [] (manifest μ zs) true a ∧ a.columns = demands μ zs ∧
      a.full = 0 ∧ a.ticks ≤ n+3*zs.length := by
  have z : manifest μ zs <+: manifest μ ys := e.map _
  simpa using h.cart.before z (by simp [manifest,q])

end FastLDMI.Blocking.Route.Pipe.Spool
