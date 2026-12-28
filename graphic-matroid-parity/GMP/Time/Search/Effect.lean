import GMP.Time.Search.Paid

/-!
# Interface of one successful calendar event

A mutation hands over a plan and a roll in addition to the new
search state. A hit has no roll and preserves all registers.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Return := (Order × Core) × Ordered.HitMark ℕ

def emptyPlan : Plan := ((0,0,0),(false,0,0,0,0),none)
def go : Ordered.HitMark ℕ := (false,0,0,0)

def halt (z : Core × Call) : Run Return :=
  Cost.bind (Cost.extend z 0 Roll.blank) fun a =>
  ret (((emptyPlan,a.2),a.1.1),true,a.1.2.round,a.1.2.x,a.1.2.y)

theorem halt_checked : Checked Bit halt := by
  unfold halt emptyPlan none Roll.blank
  certify_cost

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)} {q : Core}

abbrev Outcome (n m : ℕ) := Result (State (Node n m) Bit) (Node n m)

inductive Effect (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (k : ℕ) (fn : Node n m → Physical.Code (Node n m)) (q : Core) :
    Outcome n m → Run Return → Prop
  | apply {w : State (Node n m) Bit} {x y : Node n m}
      {p : Core} {b : Order} {tm : ℕ} {g : Node n m → Physical.Code (Node n m)}
      {xs : List (Node n m)} {live : Node n m → Bool}
      (rows : p.data.rows = q.data.rows)
      (patch : p.data.codes = (Change.revise (b.1,q.data.rows,q.data.codes)).1.2)
      (state : p.Ready G s w g)
      (ext : Physical.Advances (config G.matrix s) (baseAt G s) t w fn g)
      (act : Action G.matrix s t k x y w b.1 xs live)
      (roll : b.2 = Roll.encode ((config G.matrix s).height w) live xs)
      (bill : tm + p.credit G s ≤ q.credit G s) :
      Effect G s t k fn q (.done w) (((b,p),go),tm)
  | stop {x y : Node n m} {tm : ℕ} (bill : tm ≤ 40) :
      Effect G s t k fn q (.hit t k x y) ((((emptyPlan,#[]),q),true,k,num x,num y),tm)

theorem Written.effect {b : Run (Order × Core)} {tm : ℕ}
    (h : Written G s t k x y w fn q b) (fee : tm ≤ b.2 + 192) :
    Effect G s t k fn q (.done w) ((b.1,go),tm) := by
  obtain ⟨g,new,ext⟩ := h.state
  obtain ⟨_,_,act,roll,cost⟩ := h.bill
  have bill : tm + b.1.2.credit G s ≤ q.credit G s := by have := act.positive; omega
  exact .apply h.rows h.patch new ext act roll bill

theorem halt_eq (q : Core) (t : State (Node n m) Bit) (k : ℕ) (x y : Node n m) :
    halt (q,call t k x y) = ((((emptyPlan,#[]),q),true,k,num x,num y),2) := by
  simp only [halt,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,ret]
  rfl

end GMP.Search.Change.Core
