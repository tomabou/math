import FastLDMI.BranchCosts.Suffix
import FastLDMI.Blocking.Pipe.Tier.Placard

/-! Using the paid registration table directly, with bit-array inputs and outputs. -/

namespace FastLDMI.BranchCosts
open LDMI Steps Blocking.Tree Blocking.Tree.Tier
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Control

open MM.Schur (Flags mask mem_mask)
noncomputable section
variable {n : ℕ}

/-- Two indexed loads and a Boolean difference per output bit. -/
def diffBits (x y : Flags n) : MM.Result (Flags n) :=
  let a := MM.tabulate (MM.Bound.given n) fun i =>
    MM.Result.mk (x i && !y i) (2*fetch1 + 2*test1 + arith1 + produce 1)
  ⟨a.value,callWith 2 + a.cost + produce 1⟩

theorem diffBits_eq (x y : Flags n) :
    MM.Result.mk (mask (diffBits x y).value) (diffBits x y).cost =
      Blocking.Tree.subtract (mask x) (mask y) := by
  have a (i : Fin n) : decide (i ∈ mask x ∧ i ∉ mask y) = (x i && !y i) := by
    rw [Bool.eq_iff_iff]
    simp [mem_mask]
  simp only [diffBits,Blocking.Tree.subtract,a]

def clipRows (u : Rows n) (q : Flags n) : MM.Result (Flags n × ℕ) :=
  let y := sweepRows u q n le_rfl
  let m := diffBits q y.value.1
  ⟨(m.value,y.value.2),arith1+2*n+callWith 3+y.cost+fields 2+callWith 2+m.cost+produce 2⟩

theorem clipRows_eq (u : Rows n) (q : Flags n) :
    view (clipRows u q) = (registered u).clip (mask q) := by
  rw [Latch.clip,← scatter_eq]
  simp only [view,marked,← diffBits_eq,clipRows]

theorem clipRows_bound (u : Rows n) (q : Flags n) :
    (clipRows u q).cost ≤ 100*(n+1) := by
  have h := Latch.clip_time (registered u) (mask q)
  rw [← clipRows_eq] at h
  exact h

variable {T I : Type} [DecidableEq T] [DecidableEq I]
  (l : Axis (Axes T I)) (o : Boarding.Board T (Axes T I) n)
  (s : Global.Finder.Slots (Axes T I)) (H : Finset (Axes T I))

/-- Leave the tabulated triples intact. Lock, partner and fee fields are
subsequently accessed by index without another evaluation of `classify`. -/
def table : MM.Result (Rows n) :=
  let a := MM.tabulate (MM.Bound.given n) (Tips.classify l o s H)
  ⟨a.value,fields 4+callWith 2+a.cost+produce 3⟩

theorem table_eq : MM.Result.mk (registered (table l o s H).value) (table l o s H).cost =
    Tips.register l o s H := rfl

theorem registered_clip (q : Flags n) :
    let u := table l o s H
    let v := Tips.register l o s H
    view (clipRows u.value q) = v.value.clip (mask q) ∧ u.cost = v.cost := by
  rw [← table_eq]
  exact ⟨clipRows_eq _ _,rfl⟩

end
end FastLDMI.BranchCosts
