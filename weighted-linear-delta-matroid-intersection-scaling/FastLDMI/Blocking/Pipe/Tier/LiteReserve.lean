import FastLDMI.Blocking.Pipe.Tier.LiteDirectoryTime

/-! Each point write or class merge deposits enough credit for the next complete reset. The reset test and the residual balance are part of the interface. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

structure Room (d : Arms.Dag.Order X) where
  term : ℕ
  interval : ℕ
  positive : 0 < interval
  covers : d.axis.len+1 ≤ term*interval
  short : (interval+1)*(interval+1) ≤ term
  sorted : Sorted d

namespace Directory
variable {w : Room d} {r : Directory X}

def reserve (w : Room d) (r : Directory X) := 200*w.term*r.age

structure Funded (w : Room d) (r : Directory X) : Prop extends r.Sound where
  young : r.age < w.interval

theorem fresh [Fintype X] (w : Room d) (σ : X → X) (Z : Finset X) :
    Funded w (start d σ Z).value := ⟨sound_start w.sorted ..,w.positive⟩

def renew (w : Room d) (r : Directory X) : Result (Directory X) :=
  if r.age < w.interval then ⟨r,fetch1 + test1+produce 1⟩
  else
    let y := reset d r
    ⟨y.value,fetch1 + test1 + callWith 2 + y.cost + produce 1⟩

theorem renew_ok [Fintype X] (w : Room d) (h : r.Sound) :
    Funded w (renew w r).value ∧
    (renew w r).value.key = r.key ∧
    (renew w r).value.listed = r.listed := by
  unfold renew
  split
  next j => exact ⟨⟨h,j⟩,rfl,rfl⟩
  obtain ⟨y,x,t,g⟩ := reset_ok w.sorted r
  exact ⟨⟨y,g ▸ w.positive⟩,x,t⟩

theorem renew_cost (w : Room d) (r : Directory X) :
    (renew w r).cost + reserve w (renew w r).value ≤ 10 + reserve w r := by
  unfold renew
  split
  · simp only [];scalar_charges
  next j =>
    have k := w.covers.trans (Nat.mul_le_mul_left _ (le_of_not_gt j))
    have y := (reset_cost d r).trans (Nat.mul_le_mul_left _ k)
    have z : (reset d r).value.age = 0 := rfl
    simp only [reserve,z,mul_zero,Nat.mul_assoc]
    scalar_charges

theorem Funded.cap (h : Funded w r) :
    r.age+1 ≤ w.term ∧ (r.age+1)*(r.age+1) ≤ w.term ∧ 1 ≤ w.term := by
  have m : r.age+1 ≤ w.interval+1 := by have := h.young;omega
  have l := (Nat.mul_le_mul m m).trans w.short
  have k := (Nat.le_mul_of_pos_left (r.age+1) (Nat.zero_lt_succ r.age)).trans l
  exact ⟨k,l,by omega⟩

theorem Funded.queryCost (h : Funded w r) (a : X) :
    (r.query a).cost ≤ 160*w.term :=
  (query_cost r a).trans (Nat.mul_le_mul_left _ h.cap.2.1)

end Directory

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

