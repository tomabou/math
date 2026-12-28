import GMP.Queries.Ranks.Read

/-!
# The scalar instructions used in a request

Only the coordinates are returned by the small procedures. The
date, color and request are kept unchanged by the surrounding code.
-/

namespace GMP.Queries.Ranks

open GMP.Cost GMP.Structures
open Levels Channels
open Anchor (Item Tuple tokens Within)
open Keys (Bit)

variable {R E V : Type} {d b c t L h : ℕ} {v : Kind}
open GMP.Panels.Dispatch (Request)
open GMP.Structures.Generation (WithState)
variable {a h' k : ℕ}

variable {u : V} {y : E} {s : Frame} {i j : ℕ}
    {x : Item R} {D : Schedule.Packet} {r : Request}

namespace Port

variable {p : Port R E d b}

def result {Y : Type} (x : Run (E × Y)) (y : E) (a : Y) (k : ℕ) :=
  x.1 = (y,a) ∧ x.2 ≤ k

theorem label_result {z : Tuple (d+1)}
    (a : result (p.row (y,Schedule.atOpen v t,x)) y z k) :
    result (p.label v (pack D t c r y,x)) (pack D t c r y) z k := by
  simp only [result,label,pack,frame,a.1]
  exact ⟨trivial,a.2⟩

theorem key_result {z : Tuple b}
    (a : result (p.col (y,i,c,r)) y z k) :
    result (p.key (pack D t c r y,i)) (pack D t c r y) (c,z) k := by
  simp only [result,key,pack,frame,a.1]
  exact ⟨trivial,a.2⟩

theorem event_result {w : CutAt} {z : ℕ}
    (a : result (p.mark (y,w)) y z k) :
    result (p.event (pack D t c r y,w)) (pack D t c r y) z k := by
  simp only [result,event,pack,frame,a.1]
  exact ⟨trivial,a.2⟩

theorem prior_result {z : ℕ}
    (a : result (p.mark (y,0,i/Bounds.arity,j,i%Bounds.arity)) y z k) :
    result (p.prior (pack D t c r y,j,i)) (pack D t c r y) z (k+4) := by
  have e := event_result (D := D) (t := t) (c := c) (r := r) a
  simp only [result,prior,Cost.div,Cost.mod,Cost.bind,e.1]
  have f := e.2
  exact ⟨trivial,by omega⟩

theorem direct_result {f : R → Bit} {z : Tuple (d+1)} {w : Tuple b}
    (a : result (p.row (y,t,x)) y z (p.rate h))
    (e : result (p.col (y,t,c,r)) y w (p.rate h))
    (ans : f x.2 = contacts (tokens (d+1) z) (tokens b w)) :
    let q := p.direct (pack D t c r y,x)
    q.1.1 = pack D t c r y ∧ (q.1.2 = true ↔ f x.2 ≠ 0) ∧ q.2+2 ≤ p.fee h := by
  have l := label_result (D := D) (v := .pair) (t := t) (c := c) (r := r) a
  have g := key_result (D := D) (t := t) e
  have g' : (p.key (pack D t c r y,(pack D t c r y).2.2.1.2)).1 =
      (pack D t c r y,c,w) := g.1
  simp only [direct,Cost.bind,l.1,frame,g',ret,detect_value,ans,detect_cost]
  have g'' : (p.key (pack D t c r y,(pack D t c r y).2.2.1.2)).2 ≤ p.rate h := g.2
  have := l.2
  exact ⟨trivial,trivial,by unfold fee; omega⟩

end Port
end GMP.Queries.Ranks
