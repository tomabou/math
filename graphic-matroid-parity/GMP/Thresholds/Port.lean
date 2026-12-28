import GMP.Thresholds.Cuts

/-! # The shared coordinate procedure for the two intermediate bounds -/

namespace GMP.Queries.Thresholds

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item Cuts)
open Keys (Bit)
open Ranks (Port CutAt)
open GMP.Panels.Dispatch (Request)
open Levels Channels
open Tracks (Badge Pairs Signal Sides Ledger Source Memory span)

variable {n m Q bits d b h L t i j x H : ℕ} {G : Instance (Fin n) (Fin m)}
  {D : Data} {a : Times} {R E V : Type}
  {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
  {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

variable {U U' : Journal} {K : Book} {read : E → Book}
variable {C : ℕ} {vr : View Bit read} {q : V → Epoch G} {s s' : V}
open Schedule (Picture ViewAt Relevant)


def pair (G : Instance (Fin n) (Fin m)) (C H : ℕ) : Picture Badge (Epoch G) .pair :=
  ⟨fun _ _ _ => True,fun u i => Tracks.coordinates (room n m) (u.1.pos i),cuts C H⟩

def upper (q : V → Epoch G) (C H : ℕ) : Picture Badge V .upper :=
  ⟨fun _ _ _ => True,fun u i => Tracks.coordinates (room n m) ((q u).1.pos i),
    fun u => cuts C H (q u)⟩

def Admitted (n m C L : ℕ) (P : Item Badge → Prop) :=
  ∀ x, P x → x.1 < C ∧ x.2.2.1+1 < L ∧ Within 2 x.2.2.2 (room n m)

theorem Admitted.limits (on : Admitted n m C L P) (le : room n m ≤ L) (hi : i ≤ l.time) :
    ∀ x, P x → x.1 < C ∧ Within 2 (Tracks.coordinates (room n m) (l.pos i) x) L :=
  fun x a => ⟨(on _ a).1,Tracks.spans (u := x.2) l hi (on _ a).2.2 (on _ a).2.1 le x.1⟩

theorem Admitted.lower (on : Admitted n m C L P) (le : room n m ≤ L) (hi : i ≤ l.time) :
    ViewAt (pair G C H) (l,U) i C L P :=
  ⟨fun _ _ => trivial,on.limits le hi,fun _ _ => trivial⟩

theorem Admitted.high (on : Admitted n m C L P) (le : room n m ≤ L)
    (hi : i ≤ (q s).1.time) : ViewAt (upper q C H) s i C L P :=
  ⟨fun _ _ => trivial,on.limits le hi,fun _ _ => trivial⟩

def port (p : Source E) (vr : View Bit read) : Port Badge (Memory E) 1 3 :=
  ⟨Tracks.readRow,Tracks.readCol (Tracks.access p),pulse read,
    Tracks.readRow_checked,Tracks.readCol_checked _,pulse_checked vr,
    fun w => Tracks.rate p w + 28,(Tracks.rate_poly p).add (Poly.const 28)⟩

theorem pace (a : bits ≤ h) (p : Source E) (vr : View Bit read) :
    travelCost bits + 28 ≤ (port p vr).rate h := by
  change _ ≤ Tracks.rate p h + 28
  have := Tracks.travel_mono a
  unfold Tracks.rate
  omega

theorem row (p : Source E) (vr : View Bit read) (env : l.Sees Q bits D)
    (fit : bits ≤ h) (hi : i ≤ l.time) (z : Item Badge) :
    Port.result ((port p vr).row (((ids,y),D),i,z)) ((ids,y),D)
      (Tracks.coordinates (room n m) (l.pos i) z) ((port p vr).rate h) := by
  have a := env.row _ hi (ids,y) z
  have b := Tracks.price_mono 2 (Tracks.travel_mono fit)
  refine ⟨a.1,a.2.trans ?_⟩
  change _ ≤ Tracks.rate p h + 28
  unfold Tracks.rate
  omega

theorem col (vr : View Bit read) (env : l.Sees Q bits D) (fit : bits ≤ h)
    (a : Port.result (p.run (y,c,r)) y w (p.rate h)) (hi : i ≤ l.time) :
    Port.result ((port p vr).col (((ids,y),D),i,c,r)) ((ids,y),D)
      (Tracks.key (room n m) (l.pos i) c w) ((port p vr).rate h) := by
  have ok := Tracks.col (ids := ids) env fit a hi
  exact ⟨ok.1,ok.2.trans (Nat.le_add_right _ _)⟩

end GMP.Queries.Thresholds
