import GMP.Queries.Tracks.Port

/-!
# Query and advance at a common date
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
variable {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

theorem reply (env : l.Sees Q bits D) (fit : bits ≤ h)
    (active : Admitted l e B.C L P) (big : room n m ≤ L)
    (small : L ≤ 2^h) (lane : c < B.C) (cc : B.C ≤ 2^h)
    (a : Port.result (p.run (y,c,r)) y w (p.rate h)) (size : Fits n m L w)
    (hit : ∀ u, P (c,u) → f u = Value l w c u) :
    Ranks.Reply (port p) (picture e B.C) L h l.time l ((ids,y),D) c r P f := by
  intro i hi
  refine ⟨key (room n m) (l.pos i) c w,col env fit a hi.1,
    ⟨lane.trans_le cc,fun _ hj => (fits (l.real i hi.1) size big _ hj).trans_le small⟩,?_⟩
  cases hc : Classes.family c
  · have key' : key (room n m) (l.pos i) c w =
        applyRanks (rank (room n m) (l.pos i)) 3 w.2 :=
      ite_eq_right (by rw [hc]; decide)
    rw [key']
    apply moving (w := w.2) active hi.1 lane hc size.2.2
    intro u hu
    rw [hit _ hu,Value,hc,ite_eq_right (by decide)]
  · have key' : key (room n m) (l.pos i) c w = request w.1 :=
      ite_eq_left hc
    rw [key']
    apply stationary (w := w.1) hc
    intro u hu
    rw [hit _ hu,Value,ite_eq_left hc]

def log (p : Source E) (G : Instance (Fin n) (Fin m))
    (B : Frame) (L h : ℕ) (e : Sides) :=
  (Ranks.rules (port p) (picture (G := G) e B.C) B L h Ledger.time).log
    (Schedule.packet B L h) Ledger.time

def atDate (B : Frame) (L h t : ℕ) (y : E) (ids : Array ℕ) (D : Data) :
    Ranks.Console (Memory E) := ((Schedule.packet B L h,t),(ids,y),D)

theorem active (env : l.Sees Q bits D) (fit : bits ≤ h)
    (a : Admitted l e B.C L P) (big : room n m ≤ L) (r : GMP.Panels.Dispatch.Request)
    (c : ℕ) (p : Source E) :
    (log p G B L h e).active l (c,r,atDate B L h l.time y ids D) P :=
  ⟨rfl,ready p env fit a big⟩

theorem query (env : l.Sees Q bits D) (fit : bits ≤ h)
    (on : Admitted l e B.C L P) (big : room n m ≤ L)
    (small : L ≤ 2^h) (lane : c < B.C) (cc : B.C ≤ 2^h)
    (a : Port.result (p.run (y,c,r)) y w (p.rate h)) (size : Fits n m L w)
    (hit : ∀ u, P (c,u) → f u = Value l w c u) :
    (log p G B L h e).query l (c,r,atDate B L h l.time y ids D) P (Only c f) :=
  ⟨active env fit on big r c p,f,rfl,reply env fit on big small lane cc a size hit⟩

theorem advance (env : l'.Sees Q bits D) (fit : bits ≤ h)
    (prior : Admitted l e B.C L P) (after : Admitted l' e B.C L P) (big : room n m ≤ L)
    (step : l.Goes l' ids) (few : 2*ids.size ≤ B.D .short) (p : Source E) :
    (log p G B L h e).next l l' (0,Posts.idle,atDate B L h l.time y ids D)
      (0,Posts.idle,atDate B L h l'.time y ids D) P := by
  have before := step.prepared env
  refine ⟨step.time,active before fit prior big _ _ p,active env fit after big _ _ p,
    ?_,sent p before fit step few⟩
  rw [step.time]
  rfl

end GMP.Queries.Tracks
