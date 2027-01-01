import FastLDMI.Blocking.Pipe.Scalar.SplitPayment

/-! The two product routines are selected by the program at design time.  The split routine receives its integer chunk width from the size computation. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K]
    {a b c i j k n t m r ε δ G C H A B P : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

inductive Processor where
  | dense (s : MM.Seed)
  | split (s : MM.Seed) (grain : ℕ)

instance : Coe MM.Seed Processor := ⟨Processor.dense⟩

def Processor.use (s : Processor) (b : ℕ) (u : Buffer V W K) (rs : List V) (cs : List W) :
    Result (Mat K rs.length cs.length) :=
  match s with
  | .dense p => tile p b u rs cs
  | .split p h => splitRank p b h rs cs u

structure Coupon (s : Processor) (b A B H P : ℕ) : Prop where
  area : A*B ≤ P
  work : 1 ≤ P
  run : ∀ {V W K : Type} [Field K] (u : Buffer V W K) (rs : List V) (cs : List W),
    rs.length ≤ A → cs.length ≤ B → u.pending.length ≤ H →
    (s.use b u rs cs).value = (fun p z => u.value (rs.get p) (cs.get z)) ∧
    (s.use b u rs cs).cost ≤ P

theorem TileRule.ticket (v : TileRule s b A B H P) : Coupon s b A B H P :=
  ⟨v.area,v.work,v.run⟩

theorem TileRule.many (v : TileRule s b A B H P) (q : 0 < H) (h : H ≤ P) (d : 0 < B)
    (F : ℕ) : Coupon (.split s H) b A B F ((F/H+1)*(400*P)) := by
  have e : P ≤ (F/H+1)*(400*P) := (Nat.le_mul_of_pos_left P (by decide : 0 < 400)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine ⟨v.area.trans e,v.work.trans e,?_⟩
  intro V W K inst u rs cs r c l
  obtain ⟨x,t⟩ := splitRank_run v q h d rs cs r c u
  exact ⟨x,t.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right l) _))⟩

theorem Coupon.increase {f : Processor} (v : Coupon f b A B H P) (h : P ≤ C) :
    Coupon f b A B H C := by
  refine ⟨v.area.trans h,v.work.trans h,?_⟩
  intro V W K inst u rs cs r c l
  obtain ⟨x,t⟩ := v.run u rs cs r c l
  exact ⟨x,t.trans h⟩

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar

