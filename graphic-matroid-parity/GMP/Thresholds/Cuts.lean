import GMP.Thresholds.Marker

/-!
# Eight cuts per rectangle in a successful trial

The constant bound holds for each color channel separately.
The top family also has direct access to every prior cut.
-/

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

abbrev Epoch (G : Instance (Fin n) (Fin m)) := Ledger G × Journal

def date (q : Epoch G) := q.1.time

def cuts (C H : ℕ) (q : Epoch G) (i : ℕ) : Cuts :=
  fun c x => c < C ∧ level n c < H ∧
    ∃ t, i ≤ t ∧ t < q.1.time ∧ ∃ u ∈ tokens 3 (q.2 t (level n c)),
      Tracks.rank (room n m) (q.1.pos i) u = x

def Follows (H t : ℕ) (U U' : Journal) := ∀ j < t, ∀ d < H, U' j d = U j d

variable {C : ℕ}

theorem fresh (c x : ℕ) : ¬cuts C H (l,U) l.time c x := by
  rintro ⟨_,_,t,lo,hi,_⟩
  exact hi.not_ge lo

theorem grown (step : l.Goes l' ids) (saved : Follows H l.time U U')
    (issued : Listed n H l'.time U' K) (hi : i ≤ l.time)
    (present : cuts C H (l',U') i c x) :
    cuts C H (l,U) i c x ∨
      (c < C ∧ ∃ j < 8, pointAt l K i l.time c j = x) := by
  obtain ⟨hc,gate,t,low,old,u,hu,hx⟩ := present
  change t < l'.time at old
  change u ∈ tokens 3 (U' t (level n c)) at hu
  change Tracks.rank (room n m) (l'.pos i) u = x at hx
  rw [step.pos _ hi] at hx
  rw [step.time] at old
  rcases (Nat.lt_succ_iff.mp old).eq_or_lt with a|a
  · right
    subst t
    obtain ⟨j,hj,h₁⟩ := Anchor.token_iff.mp hu
    refine ⟨hc,j,hj,?_⟩
    rw [issued.exposes (by rw [step.time]; omega) gate,h₁,hx]
  left
  rw [saved t a _ gate] at hu
  exact ⟨hc,gate,t,low,a,u,hu,hx⟩

theorem past (issued : Listed n H l.time U K) (period : l.time ≤ b)
    (present : cuts C H (l,U) 0 c x) :
    c < C ∧ ∃ i < b, ∃ j < 8, pointAt l K 0 i c j = x := by
  obtain ⟨hc,gate,t,_,old,u,hu,hx⟩ := present
  obtain ⟨j,hj,h₁⟩ := Anchor.token_iff.mp hu
  refine ⟨hc,t,old.trans_le period,j,hj,?_⟩
  rw [issued.exposes old gate,h₁]
  exact hx

theorem bounded (fit : level n c < H)
    (lane : c < C) (lo : i ≤ j) (hi : j < l.time)
    (small : Within 3 (U j (level n c)) (room n m)) :
    ∀ x ∈ (tokens 3 (U j (level n c))).map (l.pos i), cuts C H (l,U) i c x := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  exact ⟨lane,fit,j,lo,hi,u,hu,ite_eq_left (small _ hu)⟩

end GMP.Queries.Thresholds
