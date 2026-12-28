import GMP.Thresholds.Port

/-! # Reading and maintaining the interval start -/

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


theorem active (vr : View Bit read) (p : Source E)
    (env : l.Sees Q bits D) (fit : bits ≤ h)
    (on : Admitted n m B.C L P) (large : room n m ≤ L) :
    Ranks.Ready (port p vr) (pair G B.C H) B L h l.time (l,U) ((ids,y),D) P :=
  ⟨fun _ a => on.lower large a.1,row _ _ env fit le_rfl,fun a => (by cases a),
    fun _ => fresh⟩

theorem saved (vr : View Bit read) (p : Source E)
    (env : l.Sees Q bits D) (fit : bits ≤ h) (large : room n m ≤ L)
    (listed : Listed n H l.time U (read y)) (horizon : l.time ≤ B.T) (k : 8 ≤ B.k)
    (eq : q s = (l,U)) :
    Ranks.Past (port p vr) (upper q B.C H) B L h s ((ids,y),D) := by
  constructor
  · intro i _ c _ j _
    obtain ⟨r,lo⟩ := pulse_spec env (Nat.zero_le _) ids y read i c j
    refine ⟨congrArg Prod.fst r.1,r.2.trans (pace fit p vr),?_⟩
    exact (congrArg Prod.snd r.1).trans_lt (lo.trans_le large)
  intro c x hx
  change cuts B.C H (q s) 0 c x at hx
  rw [eq] at hx
  obtain ⟨hc,i,hi,j,hj,hx⟩ := past listed horizon hx
  exact ⟨hc,i,hi,j,hj.trans_le k,
    (congrArg Prod.snd (pulse_spec env (Nat.zero_le _) ids y read i c j).1.1).trans hx⟩

theorem upper_ready (vr : View Bit read) (p : Source E)
    (env : l.Sees Q bits D) (fit : bits ≤ h)
    (on : Admitted n m B.C L P) (large : room n m ≤ L)
    (listed : Listed n H l.time U (read y)) (horizon : l.time ≤ B.T) (k : 8 ≤ B.k)
    (eq : q s = (l,U)) :
    Ranks.Ready (port p vr) (upper q B.C H) B L h l.time s ((ids,y),D) P := by
  refine ⟨fun i a => on.high large ?_,?_,fun _ => saved vr p env fit large listed horizon k eq,
    fun bad => (bad rfl).elim⟩
  · rw [eq]
    exact a.1
  intro x
  change Port.result _ _ (Tracks.coordinates (room n m) ((q s).1.pos 0) x) _
  rw [eq]
  exact row p vr env fit (Nat.zero_le _) x

end GMP.Queries.Thresholds
