import GMP.Queries.Schedule.Flat

/-!
# The final device

Outside the domain of meaningful row coordinates a scalar
routine may return a fixed dummy. During a date, the dummy
must be independent of the current request.
-/

namespace GMP.Queries.Schedule

open Levels Channels
open Epoch (Protocol)
open Anchor (Item Tuple)
open Keys (Bit)
open GMP.Cost

variable {R V Z : Type} {v : Kind} {b L h M a : ℕ} {s : Frame}
  {q : Picture R V v} {r : Routines R Z v.d b} {p : Protocol V (Item R) Z}

def Uniform (r : Routines R Z v.d b) (p : Protocol V (Item R) Z) (h : ℕ) :=
  ∃ f : V → Item R → Tuple (v.d+1),
    ∀ {u z P}, p.active u z P → Leaf.Produces r.label z (f u) (r.rate h)

theorem CheckedAt.last {w : ℕ → ℕ} (e : CheckedAt r q p s L h) (n : Parameters s L h M a)
    (ne : v ≠ .upper) (all : Uniform r p h) (pr : EndWorks R v.d b w) :
    Final (bottom r pr) p h := by
  obtain ⟨f,fill⟩ := all
  refine ⟨f,⟨?_,?_,?_,?_⟩⟩
  · intro u z P x
    have g := (e.seen n x).bits
    exact ⟨g.1,g.2.trans (fee_cap _ _)⟩
  · intro u z P x i
    exact ⟨(fill x i).1,(fill x i).2.trans (le_cap _ _)⟩
  · intro u z P value x
    obtain ⟨y,key,cost,ans⟩ := e.here n ne x
    have on := (e.query x).1
    obtain ⟨read,time⟩ := e.clock on
    change (instant r.clock r.key z).1.1 = _ ∧ (instant r.clock r.key z).2 ≤ cap h (r.rate h)
      ∧ ∀ i, P i → Anchor.score (v.d+1) b h (i,f u i) (instant r.clock r.key z).1.2 = value i
    simp only [instant,Cost.bind,read,key]
    refine ⟨True.intro,?_,?_⟩
    · unfold cap fee
      omega
    · intro i ok
      have m := (e.first on).label i ok
      rw [opened ne] at m
      have label := (Prod.mk.inj ((fill on i).1.symm.trans m.1)).2
      rw [label,ans i ok]
  · intro u u' z z' P x
    exact ⟨(e.shift x).1,(e.shift x).2.trans (le_cap _ _)⟩

end GMP.Queries.Schedule
