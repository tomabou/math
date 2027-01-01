import FastLDMI.Global.Concrete.Preparation
import FastLDMI.Audit.ChoiceErase.Scatter

/-! # Eliminating preimage choice at each of the four actual online relays

The universal statement for `pull` is extensional. At run time the charged
relays read the *stored* receipts directly. They never take an arbitrary
table-building function as a unit-time instruction. -/

namespace FastLDMI.Audit.ChoiceErase
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor
  Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open Control Lite
noncomputable section
variable {I X K B : Type} [LinearOrder I] [LinearOrder X] [Field K]
    [Fintype I] [Fintype X] {w : Zone I X K} {q : Room w.plan.slot}
    {μ : List X} {v : Seed I X K}

def pull (cold : X → Option I) (src : I → B) (dflt : X → B) (a : X) : B :=
  match cold a with
  | some i => src i
  | none => dflt a

omit [LinearOrder I] [LinearOrder X] [Fintype I] [Fintype X] [Field K] in
/-- A single already-installed inverse indexes every component of the
mathematical row table. No injectivity is needed for this extensional lemma. -/
theorem pull_eq (ord : I → X) (src : I → B) (dflt : X → B) :
    pull (rowTable ord some (fun _ => none)) src dflt = rowTable ord src dflt := by
  funext a
  by_cases h : ∃ i, ord i = a
  · simp only [pull,rowTable,dif_pos h]
  simp only [pull,rowTable,dif_neg h]

/-- The run-time poll with zero or one address lookup. The number of protocol
operations is inherited verbatim from the controller, which has a shorter
path when no input has arrived. -/
def request {A : Type} (addr : A → Option I) : Option A → MM.Result (Output I A (Option A))
  | none => ⟨none,localOps 1 1 1⟩
  | some x => ⟨some (Spool.ink addr x,none),callWith 1+invoiceTime+localOps 4 1 10⟩

def handoff {A : Type} (addr : A → Option I) : Option A → MM.Result (Output I A (Option A))
  | none => ⟨none,localOps 1 1 1⟩
  | some x => ⟨some (Spool.ink addr x,none),invoiceTime+localOps 5 1 10⟩

variable [DecidableEq K]

/-- Exact equality of the four physical polling functions, not just their
behavior on states actually reached in the analysis. -/
structure ByLookup (w : Zone I X K) (q : Room w.plan.slot) (μ : List X)
    (v : Seed I X K) : Prop where
  installed : Supplied.Installed w q μ v
  table : ∀ {B : Type} (src : I → B) (dflt : X → B),
      pull v.book.2 src dflt = rowTable w.plan.ord src dflt
  inverse : ∀ a i, v.book.2 a = some i ↔ w.plan.ord i = a
  pre₁ : (preLeft w q).look = request (Supplied.left v)
  pre₂ : (preRight w q).look = request (Supplied.right v)
  post₁ : (postLeft w q).look = request (Supplied.first v)
  post₂ : ∀ b : Lite.Stage w q, (release b).look = handoff (Supplied.second v)

theorem byLookup (o : Function.Injective w.plan.ord) (h : Supplied.Installed w q μ v) :
    ByLookup w q μ v := by
  refine ⟨h,?_,?_,?_,?_,?_,?_⟩
  · intro B src dflt
    rw [h.inverse]
    exact pull_eq _ _ _
  · intro a i
    rw [h.inverse,← Slot.cold_eq w o]
    unfold Slot.asCold
    have x := scatter_inverse w o Slot.blank a i
    rwa [scatter_exact] at x
  · rw [h.previous]
    funext s
    cases s <;> rfl
  · rw [h.next]
    funext s
    cases s <;> rfl
  · rw [h.forward]
    funext s
    cases s <;> rfl
  · intro b
    rw [h.backward]
    funext s
    cases s <;> rfl

theorem all_lookups (o : Function.Injective w.plan.ord)
    {L : Finset I} {hs : List (Finset I)} {vs : List (Seed I X K)}
    (c : Supplied.Complete w q μ L hs vs) (e : v ∈ vs) :
    ∃ A H, ByLookup ((w.atLive A).slab H) q μ v := by
  induction c with
  | nil => contradiction
  | @cons A H _ s _ h _ ih =>
    rcases List.mem_cons.mp e with rfl | e
    · exact ⟨A,H,byLookup o h⟩
    exact ih e

end
end FastLDMI.Audit.ChoiceErase
