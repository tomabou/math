import GMP.Time.Search.Guarded

/-!
# Scalar filters and updates parameterized by the phase

A candidate consists only of slot indices. An accepted key is
always interpreted against the live state, including the current
levels and the union directory after all previous operations.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

abbrev Clock := ℕ × Change.Core
abbrev Station (Z : Type) := Clock × Z
abbrev Body (n m : ℕ) := State (Node n m) Bit
abbrev Chart (n m : ℕ) := Node n m → Physical.Code (Node n m)
abbrev Layout (K : Type) (n m : ℕ) := Grid K (Body n m) (Node n m)

structure Channel (K : Type) where
  scalar : Scalar Bit K
  blank : K
  test : Clock × K → Run Bool
  update : Clock × K → Run Core.Return
  tested : Expr Bit test
  changed : Checked Bit update
  cost : ∀ z, (test z).2 ≤ 233

def lower : Channel GrowKey where
  scalar := .pair .index .index
  blank := growKey 0 0
  test := Core.testLower
  update := Core.growRun
  tested := Core.testLower_checked
  changed := Core.growRun_checked
  cost z := (Core.testLower_cost z).trans (by decide)

def upper : Channel JoinKey where
  scalar := .pair .index (.pair .index .index)
  blank := joinKey 0 0 0
  test := Core.testUpper
  update := Core.joinRun
  tested := Core.testUpper_checked
  changed := Core.joinRun_checked
  cost := Core.testUpper_cost

variable {K Z : Type} [LinearOrder K] {n m : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {k : ℕ}

structure Matches (D : Channel K) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (k : ℕ) (A : Layout K n m) : Prop where
  test : ∀ {q : Change.Core} {t : Body n m} {f : Chart n m}, q.Ready G s t f →
    ∀ z, (D.test ((k,q),z)).1 = true ↔ A.live t z
  update : ∀ {q : Change.Core} {t : Body n m} {f : Chart n m}, q.Ready G s t f →
    ∀ z, A.inv t → A.First t z → Core.Effect G s t k f q (A.act z t) (D.update ((k,q),z))
  law : A.Law

theorem lower_matches (hs : UMP.Independent G.matrix s) (k : ℕ) :
    Matches lower G s k (Core.lowerGrid G.matrix s k) where
  test a
    | (i,j) => a.testLower_eq hs k i j
  update a
    | (_i,_j) => fun r u => a.grow hs r u
  law := grow_law (law hs) k

theorem upper_matches (hs : UMP.Independent G.matrix s) (k : ℕ) :
    Matches upper G s k (Core.upperGrid G.matrix s k) where
  test a
    | (h,i,j) => a.testUpper_eq hs k h i j
  update a
    | (_h,_i,_j) => fun r u => a.join hs r u
  law := join_law (law hs) k

end GMP.Search.Schedule
