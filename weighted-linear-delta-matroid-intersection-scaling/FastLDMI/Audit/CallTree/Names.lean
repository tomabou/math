import FastLDMI.Audit.CallTree.Calculations
import FastLDMI.Audit.CallTree.Fragments

/-! # Propagation of calculation provenance through a full expansion -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


def Fragment.listed (a : Catalogue) : Fragment → Prop
  | .unit e => e.recognized a
  | .effect p _ _ _ => p.listed a

theorem Fragment.recognized {f : Fragment} {a : Catalogue} {l : List Piece}
    (q : f.listed a) (t : f.proceeds l) : Recognized a l := by
  cases f with
  | unit e =>
    rw [proceeds] at t
    subst l
    intro x s
    obtain rfl := List.mem_singleton.mp s
    exact q
  | effect p => exact p.recognized q t

theorem Sequence.recognized {a : Catalogue} {l : List Fragment} {i : List Piece}
    (u : ∀ e ∈ l, Fragment.listed a e) (t : Sequence l i) : Recognized a i := by
  induction t with
  | nil => simp [Recognized]
  | cons p _ ih =>
    exact recognized_append (Fragment.recognized (u _ List.mem_cons_self) p)
      (ih (fun e h => u e (List.mem_cons_of_mem _ h)))

namespace Handler
open Numeric.Entry

structure Listed {m i : ℕ} {K X : Type} {C : StorageOps m i K X} {E : ChartEngine m i K X}
    (a : Handler C E) (q : Catalogue) : Prop where
  mount : ∀ z, (a.mount z).listed q
  read : ∀ x, (a.read x).listed q
  forest : ∀ x, (a.forest x).listed q
  command : ∀ x r, (a.command x r).listed q

variable {K : Type} [Field K] {n x y : ℕ} {v : Envelope.Backend n x y K}

omit [Field K] in
theorem listed {a : Handler v.storage v.engine} {q : Catalogue} (d : a.Listed q) (e : Bottom v) :
    (bottom a e).listed q := by
  cases e with
  | reduction | scaling => exact trivial
  | nested l =>
    cases l with
    | entry e =>
      cases e with
      | field | build => exact trivial
      | mount z => exact d.mount z
      | forest x => exact d.forest x
    | engine e =>
      cases e with
      | instruction => exact trivial
      | command c => exact d.command c.source c.request
    | retrieval x => exact d.read x
    | finalOp | field => exact trivial

theorem trace_listed {a : Handler v.storage v.engine} {q : Catalogue} (d : a.Listed q)
    (f : Forest v) {l} (p : Sequence (pieces a f) l) : Recognized q l := by
  apply Sequence.recognized _ p
  intro e s
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp s
  exact listed d e

end Handler

end
end FastLDMI.CallTree
