import GMP.Queries.Tracks.Swapped

/-!
# Uniform instructions for the short calendar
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

def borrow (p : Source E) (z : (Array ℕ × E) × Probe) :=
  let v := frame p.run (z.1.1,z.1.2,z.2)
  (((v.1.1,v.1.2.1),v.1.2.2),v.2)

def access (p : Source E) : Source (Array ℕ × E) :=
  ⟨borrow p,by certify_cost [p.checked],p.rate,p.poly⟩

def rate (p : Source E) (h : ℕ) :=
  p.rate h + price 2 (travelCost h)+price 3 (travelCost h)+travelCost h+22

theorem rate_poly (p : Source E) : Poly (rate p) :=
  (((p.poly.add (price_poly travel_poly 2)).add (price_poly travel_poly 3)).add
    travel_poly).add (Poly.const 22)

def port (p : Source E) : Port Badge (Memory E) 1 3 :=
  ⟨readRow,readCol (access p),mark,readRow_checked,readCol_checked (access p),
    mark_checked,rate p,rate_poly p⟩

theorem ready (p : Source E) (env : l.Sees Q bits D) (fit : bits ≤ h)
    (active : Admitted l e B.C L P) (big : room n m ≤ L) :
    Ranks.Ready (port p) (picture e B.C) B L h l.time l ((ids,y),D) P := by
  refine ⟨fun _ a => view active a.1 big,?_,fun a => (by cases a),?_⟩
  · intro z
    have a := env.row _ le_rfl (ids,y) z
    have b := price_mono 2 (travel_mono fit)
    exact ⟨a.1,a.2.trans (show _ ≤ rate p h by unfold rate; omega)⟩
  · intro _ j k
    exact no_swaps j k

theorem sent (p : Source E) (env : l.Sees Q bits D) (fit : bits ≤ h)
    (shift : l.Goes l' ids) (few : 2*ids.size ≤ B.D .short) :
    Ranks.Sent (port p) (picture e B.C) B h l.time l l' ((ids,y),D) := by
  refine ⟨fun _ a => fixed shift a.1,?_,?_⟩
  · intro i hi c _ j _
    have k := mark_spec env hi.1 ids y l.time c j
    have := travel_mono fit
    exact ⟨congrArg Prod.fst k.1,k.2.trans (show _ ≤ rate p h by unfold rate; omega)⟩
  · intro i hi c x a
    rcases more shift hi.1 few a with old|⟨h,j,hj,rfl⟩
    · exact .inl old
    · exact .inr ⟨h,j,hj,congrArg Prod.snd (mark_spec env hi.1 ids y l.time c j).1⟩

theorem col {w : Signal} (env : l.Sees Q bits D) (fit : bits ≤ h)
    (a : Port.result (p.run (y,c,r)) y w (p.rate h)) (hi : i ≤ l.time) :
    Port.result ((port p).col (((ids,y),D),i,c,r)) ((ids,y),D)
      (key (room n m) (l.pos i) c w) ((port p).rate h) := by
  have prem : Port.result ((access p).run ((ids,y),c,r)) (ids,y) w ((access p).rate h) := by
    simp only [Port.result,access,borrow,frame,a.1]
    exact ⟨trivial,a.2⟩
  have k := readCol_spec env hi prem
  have m := price_mono 3 (travel_mono fit)
  refine ⟨k.1,k.2.trans ?_⟩
  change p.rate h + price 3 (travelCost bits)+7 ≤ rate p h
  unfold rate
  omega

end GMP.Queries.Tracks
