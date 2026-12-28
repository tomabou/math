import GMP.Queries.Levels.Sequence

/-!
# The one-family and two-family stacks

The two parts of J3 share all state, all channel names and the
same charged mutation path. Their common interface is at the
rounded square root of the horizon.
-/

namespace GMP.Queries.Levels

open Anchor (Item Tuple)
open Epoch (Protocol Supports Program)
open Channels (End EndPaid Terminal)
open GMP.Structures (Poly)

structure Bottom (R Z : Type) (d b : ℕ) where
  source : End R Z d b
  price : ℕ → ℕ
  scalar : ℕ → ℕ
  paid : EndPaid source
  works : Channels.EndWorks R d b price
  poly : Poly scalar

variable {R Z V : Type} {v : Kind} {a b d e k j h B M m : ℕ} {s : Frame}
  {L : Protocol V (Item R) Z} {c : Family R Z v a b k}
  {u : Family R Z .upper a b k} {l : Family R Z .lower a e k}
  {t : Bottom R Z d e}

def Bottom.program (t : Bottom R Z d e) :=
  (Channels.finish t.source t.paid t.works t.poly).program

def Final (t : Bottom R Z d e) (L : Protocol V (Item R) Z) (h : ℕ) :=
  ∃ g : V → Item R → Tuple (d+1), Terminal t.source L h (t.scalar h) g

theorem Final.build (z : Final t L h) (n : m ≤ B) (time : s.T ≤ B) :
    Built t.program L s m h B 1 := by
  obtain ⟨_,x⟩ := z
  exact ⟨(x.exact t.paid t.works t.poly).supports n time (s.posT.trans_le time) s.posA⟩

theorem single (p : v = .short ∨ v = .pair) (high : s.top ≤ s.step*j)
    (c₁ : Good c L s h M j) (z : Final t L h)
    (fit : slots a m j ≤ M) (room : M ≤ B) (cost : s.fixed v ≤ B) :
    Built (c.stack t.program j) L s m h B s.T := by
  have root : s.W v j = s.T := by
    rcases p with rfl|rfl
    · exact (s.cap high).1
    · exact (s.cap high).2.1
  have low := s.floor (v := v) (by rcases p with rfl|rfl <;> decide)
  have leaf := z.build (fit.trans room) ((Frame.horizon_le c₁.pos _).trans cost)
  rw [← low] at leaf
  exact root ▸ c₁.build cost room fit leaf

theorem double (high : s.top ≤ s.step*j)
    (top : Good u L s h M j) (bottom : Good l L s h M j) (z : Final t L h)
    (fit : slots a m (j+j) ≤ M) (room : M ≤ B) (cost : s.fixed .upper ≤ B) :
    Built (u.stack (l.stack t.program j) j) L s m h B s.T := by
  rw [slots_add] at fit
  have low : s.W .lower 0 = 1 := s.floor (by decide)
  have leaf := z.build (fit.trans room) ((Frame.horizon_le top.pos _).trans cost)
  rw [← low] at leaf
  have mid := bottom.build cost room fit leaf
  rw [(s.cap high).2.2.2,← s.old_start] at mid
  have whole := top.build cost room ((slots_ge a _ j).trans fit) mid
  rwa [(s.cap high).2.2.1] at whole

end GMP.Queries.Levels
