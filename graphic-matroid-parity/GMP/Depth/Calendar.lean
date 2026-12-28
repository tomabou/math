import GMP.Depth.Port

/-!
# Coordinates indexed by the opening time

A lower threshold is read from a pivot at date t, translated in
the coordinate system of date i. Two different openings may
translate the same pivot to different sets of thresholds.
-/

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

structure Calendar (G : Instance (Fin n) (Fin m)) where
  history : Ledger G
  pages : Journal
  rows : ℕ → Badge → Row
  marks : ℕ → ℕ → ℕ → Pair

variable {A A' : Calendar G} {C : ℕ}

namespace Calendar

def epoch (A : Calendar G) : Thresholds.Epoch G := (A.history,A.pages)
def date (A : Calendar G) := A.history.time

def cuts (A : Calendar G) (C H i : ℕ) : Cuts :=
  fun c x => c < C ∧ level n c < H ∧
    ∃ t, i ≤ t ∧ t < A.date ∧
      x ∈ tokens 4 (Tracks.applyRanks (rank A.history i) 4 (A.marks i t c))

theorem fresh (A : Calendar G) (c x : ℕ) : ¬ A.cuts C H A.date c x := by
  rintro ⟨_,_,t,lo,hi,_⟩
  exact hi.not_ge lo

theorem bounded (hd : level n c < H) (hc : c < C) (lo : i ≤ t) (hi : t < A.date)
    (within : Within 4 (A.marks i t c) (room n m)) :
    ∀ x ∈ (tokens 4 (A.marks i t c)).map (A.history.pos i), A.cuts C H i c x := by
  intro x on
  refine ⟨hc,hd,t,lo,hi,?_⟩
  rw [rank,Tracks.apply_valid (d := 4) (y := A.marks i t c) within]
  exact on

structure Follows (H : ℕ) (A A' : Calendar G) (ids : Array ℕ) : Prop where
  step : A.history.Goes A'.history ids
  old : Thresholds.Follows H A.date A.pages A'.pages
  rows : ∀ i ≤ A.date, A'.rows i = A.rows i
  marks : ∀ i ≤ A.date, ∀ t < A.date, ∀ c, level n c < H → A'.marks i t c = A.marks i t c

theorem Follows.grown (step : Follows H A A' ids) (hi : i ≤ A.date)
    (present : A'.cuts C H i c x) :
    A.cuts C H i c x ∨ (c < C ∧ ∃ j < 16,
      point A.history i j (A'.marks i A.date c) = x) := by
  obtain ⟨hc,hd,t,lo,old,hx⟩ := present
  rw [rank,step.step.pos i hi] at hx
  have next : A'.date = A.date+1 := step.step.time
  rw [next] at old
  rcases (Nat.lt_succ_iff.mp old).eq_or_lt with eq|lt
  · subst t
    obtain ⟨j,hj,id⟩ := Anchor.token_iff.mp hx
    exact .inr ⟨hc,j,hj,id⟩
  rw [step.marks i hi t lt c hd] at hx
  exact .inl ⟨hc,hd,t,lo,lt,hx⟩

end Calendar

end GMP.Queries.Depth

