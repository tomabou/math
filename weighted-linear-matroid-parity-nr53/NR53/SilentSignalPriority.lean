import NR53.SilentPopTest
import NR53.ReserveInbox

/-! Read the two boosted priorities at their requested indices. There is no initialization cost for a table of all boosted priorities. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {C : I → Config F} {G : I → Bins} {H : I → Agenda}
  {Y₀ : I → Mem Bool} {c : Config F} {g : OrderTree.Log.Book} {α : ℕ}
  {tips : Mem ℕ}
variable {V₀ : I → Badge} {v : Badge} {z : Agenda} {Z : I → Bins}
  {O : I → Office F} {y : Foyer F} {A₁ : I → Inbox} {A₂ : I → Sides}
variable {u₀ : X → Config F} {b₀ : X → Data F} {r₀ : X → Mem ℕ}
  {h₀ : X → Inbox} {j₀ : X → ℕ} {e₀ : X → Reserve.Event} {v₀ : X → Badge}
  {g₀ : X → Bins} {L₁ : I → ℕ}

theorem fixed_priority (u : Fixed F u₀) (b : Fixed F b₀) (r : Fixed F r₀) (j : Fixed F j₀) :
    Fixed F (fun i => priorityAt (u₀ i) (b₀ i) (r₀ i) (j₀ i)) := by
  have h := (fixed_oldAt u.fst j).both ((b.snd.fst.get j).eq j)
  have z := r.get j
  exact Fixed.by_test (j.lt u.snd.snd.fst) (h.branch (u.snd.snd.fst.inc z) z) (.num 0)

theorem fixed_offer (u : Fixed F u₀) (b : Fixed F b₀) (r : Fixed F r₀)
    (h : Fixed F h₀) (e : Fixed F e₀) :
    Fixed F (fun i => Reserve.offer (priorityAt (u₀ i) (b₀ i) (r₀ i)) (h₀ i) (e₀ i)) := by
  have l := e.snd
  have m := h.snd.get e.fst
  have a := fixed_priority u b r l.fst
  have d := fixed_priority u b r m.fst
  have g := (m.snd.eq (.num 0)).either ((l.snd.eq (.num 0)).neg.both
    ((d.lt a).either ((d.eq a).both (m.snd.lt l.snd).neg)))
  exact Fixed.by_test (e.snd.snd.eq (.num 0)) h
    ((e.fst.pushId h.fst).pair (h.snd.put e.fst (g.branch l m)))

theorem fixed_allowed (u : Fixed F u₀) (a : Fixed F v₀) (j : Fixed F j₀) :
    Fixed F (fun i => allowed (dispatchFor (u₀ i) (g₀ i) (v₀ i)) (j₀ i)) :=
  ((j.lt u.snd.snd.fst).both (fixed_applies u a j)).both
    ((wide_at_cost u.fst j).both (fixed_oldAt u.fst j)).neg

end NR53.Reserve.Splice
