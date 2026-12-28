import GMP.Depth.Calendar
import GMP.Thresholds.Program

/-! # Reading the old prefix of the upper tape after appending a pivot -/

namespace GMP.Queries.Depth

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

open Thresholds (Book Journal level Follows Listed)
open Ranks (RowAt ColAt)
open Ranks.Port (result)
open Schedule (Picture ViewAt Relevant)
open GMP.Structures.Generation (WithState)

variable {q : Feed E} {z : Item Badge} {v : Choice} {u₀ : Row} {v₀ : Pair}
variable {A A' : Calendar G} {C : ℕ}
variable {U U' : Journal} {K : Book} {read : E → Book} {vr : View Bit read}
open Thresholds (frameFor status InRange)
open Tracks (width blank)

def Prefix (n H t : ℕ) (U : Journal) (K : Book) :=
  ∀ j < t, ∀ c, level n c < H → ∀ a, Thresholds.position K j c a =
    (Anchor.select 3 (U j (level n c),a)).1

theorem current (ok : Listed n H t U K) : Prefix n H t U K :=
  fun _ lt _ hd => ok.get lt hd

theorem prior (ok : Listed n H A'.date A'.pages K) (step : Calendar.Follows H A A' ids) :
    Prefix n H A.date A.pages K := by
  intro j hj c hd a
  have lt : A.date < A'.date := step.step.time.ge
  rw [ok.get (hj.trans lt) hd,step.old _ hj _ hd]

theorem high (vr : View Bit read) (p : Source E)
    (env : A.history.Sees Q bits D) (fit : bits ≤ h)
    (on : Thresholds.Admitted n m B.C L P) (large : room n m ≤ L)
    (old : Prefix n H A.date A.pages (read y)) (horizon : A.date ≤ B.T) (arity : 8 ≤ B.k) :
    Ranks.Ready (Thresholds.port p vr) (Thresholds.upper Calendar.epoch B.C H) B L h
      A.date A ((ids,y),D) P := by
  refine ⟨fun i a => on.high large a.1,?_,?_,fun bad => (bad rfl).elim⟩
  · intro x
    exact Thresholds.row p vr env fit (Nat.zero_le _) x
  intro _
  constructor
  · intro i _ c _ j _
    obtain ⟨r,lo⟩ := Thresholds.pulse_spec env (Nat.zero_le _) ids y read i c j
    exact ⟨congrArg Prod.fst r.1,r.2.trans (Thresholds.pace fit p vr),
      (congrArg Prod.snd r.1).trans_lt (lo.trans_le large)⟩
  intro c x hx
  obtain ⟨hc,hd,i,_,hi,u,hu,hx⟩ := hx
  obtain ⟨j,hj,hx₀⟩ := Anchor.token_iff.mp hu
  refine ⟨hc,i,hi.trans_le horizon,j,hj.trans_le arity,?_⟩
  refine (congrArg Prod.snd (Thresholds.pulse_spec env (Nat.zero_le _) ids y read i c j).1.1).trans ?_
  rw [Thresholds.pointAt,old i hi c hd j]
  exact (congrArg (Tracks.rank (room n m) (A.history.pos 0)) hx₀).trans hx

end GMP.Queries.Depth

