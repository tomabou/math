import FastLDMI.Audit.History.Page

/-! # Local bounds used by the price-changing commands

In addition to the movement width we need the original fee bound at the
two instructions which may call repricing: consumption of a marked
batch and preparation in a medium trial. Only those two source frames
are requested. The traversal parallels Audit.Price.Trial and deals with
the same certified commands.
-/

namespace FastLDMI.Audit.Mass.Pieces
open Numeric Numeric.Dispatch CallTree
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 1900
set_option maxRecDepth 3200

variable {I K X : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock} {l : Dual.Limits}
  {i j : Log E} {z : Zone} {P : Mask m} {r : Route m}
  {k : Choice} {w : Window} {d : Fin m → ℕ} {ind : Bool} {c : Option ℕ}

def Legal (l : Dual.Limits) (a : Command E) : Prop :=
  match a.request with
  | .consume _ | .prepare _ => Dual.Frame l E a.source
  | .raise _ _ d _ => Dual.WidthBound l d
  | _ => True

def Listed (l : Dual.Limits) (i : Log E) : Prop :=
  ∀ a ∈ commands i, Legal l a

theorem cat (u : Listed l i) (v : Listed l j) : Listed l (i ++ j) := by
  intro c mem
  rw [cmd_append,List.mem_append] at mem
  exact mem.elim (u c) (v c)

theorem empty (h : commands i = []) : Listed l i := by
  intro c u
  simp only [h,List.not_mem_nil] at u

theorem listed {q : Request (Fin t) (Fin m)} {s : X} {n : ℕ}
    (r : E.call x q s n) (h : Legal l (actual r)) : Listed l (issue r) := by
  intro a p
  rw [cmd_issue,List.mem_singleton] at p
  subst a
  exact h

theorem alignment (h : Align E x y i) : Listed l i := by
  cases h with
  | go p =>
    refine cat (empty ?_) (listed p trivial)
    simp only [alignPre,cmd_append,cmd_instructions,cmd_operations,List.nil_append]

theorem request (h : Ask E P ind c x y d i) : Listed l i := by
  cases h with
  | @go x _ _ a =>
    refine cat (empty ?_) (listed a trivial)
    simp only [askPre,cmd_append,cmd_instructions,cmd_operations,List.nil_append]

theorem trial (h : Trial E z P x y d i) (p : Dual.Frame l E x) : Listed l i := by
  cases h with
  | unit =>
    apply empty
    simp only [initialCheck,cmd_append,cmd_instructions,cmd_operations,List.nil_append]
  | small _ _ a =>
    exact cat (empty (cmd_instructions ..)) (request a)
  | medium _ _ prep a =>
    exact cat (cat (empty (cmd_instructions ..)) (listed prep p)) (request a)

theorem raise (h : Up E P ind d x y i) (s : Dual.Shift l E x d y) : Listed l i := by
  cases h with
  | go q =>
    refine cat (empty ?_) (listed q s.width)
    simp only [upPre,cmd_append,cmd_instructions,cmd_operations,List.nil_append]

theorem search (h : Search E z x y i) (f : Dual.Frame l E x) : Listed l i := by
  cases h with
  | go p g =>
    refine cat (cat (empty (cmd_instructions ..)) (listed p ?_)) (alignment g)
    cases h : z.high <;> simp [Legal,actual,Engine.searchRequest,h,f]

end FastLDMI.Audit.Mass.Pieces
