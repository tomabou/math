import FastLDMI.Blocking.Pipe.Layering

/-! DP4 and DP5 at arbitrary positive granularities. A true success costs at most one trailing burst per layer. All requested columns of the ideal prefix have been fetched when the dispatcher returns. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

variable {root : Tower I A S} {child : Tower I O Y}
    {u v : Y} {w : Bool} {kind : Bill I}

structure Served (win : Bool) (xs us : List A) : Prop where
  includes : ∃ tail, us = xs ++ tail
  endOfInput : win = false → us = xs

def Dispatched (L cap : ℕ) (root : Tower I A S) (s : S) (us : List A)
    (C : Finset I) (win : Bool) (a : Bill I) :=
  ∃ t b n, Drive L cap root s us C t win b n ∧
    a.columns ⊆ b.columns ∧ b.gas L C ≤ a.gas L C + slack L cap root.depth ∧
    n * cap ≤ root.depth * (b.gas L C + cap) ∧
    ∀ r w d m, Drive L cap root s us C r w d m → t = r ∧ win = w ∧ b = d ∧ n = m

theorem schedule (h : Exact root s xs win a) (i : Served win xs us)
    (L : ℕ) (c : 0 < cap) (C : Finset I) :
    Dispatched L cap root s us C win a := by
  cases win with
  | true =>
    obtain ⟨_,_,_,z,q,g⟩ := (Drive.covers root L c).hit h rfl i.includes C
    exact ⟨_,_,_,z,q,g,Drive.economy root L cap z,fun _ _ _ _ y => Drive.lone root L cap z y⟩
  | false =>
    rw [i.endOfInput rfl]
    obtain ⟨_,_,_,_,z,e,_,b⟩ := (Drive.covers root L c).resume h
      (show xs = xs ++ [] by simp) (by simp) C
    refine ⟨_,_,_,z,?_,?_,Drive.economy root L cap z,fun _ _ _ _ y => Drive.lone root L cap z y⟩
    · rw [e,b rfl,Bill.join_empty]
    rw [e,Bill.gas_join]
    omega

theorem Bill.unspent (a : Bill I) (L : ℕ) :
    a.gas L ∅ = a.ticks + L*(a.full + a.columns.card) := by simp [Bill.gas]

end FastLDMI.Blocking.Route.Pipe.Spool
