import FastLDMI.Blocking.Pipe.Scalar.ChooseLevel

/-! Compute all integer widths by repeated multiplication. Each exponent depends only on the selected finite-grid index. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open OAI.LinearAlgebra.MatrixExponent Finset
noncomputable section
namespace Curve

variable {K : Type} [Field K] [DecidableEq K] {r j m n p k : ℕ}

structure Sizes where
  capacity : ℕ
  globalRank : ℕ
  successes : ℕ
  localRank : ℕ
  levels : ℕ
  side : ℕ
  trail : ℕ
  group : ℕ
  bulk : ℕ

def plan (g : Shape) (b : ℕ) : Sizes :=
  ⟨b^g.full,b^g.half,b^g.hits,b^g.room,b^g.depth,b^g.slab,b^g.scan,b^g.batch,b^g.pull⟩

def dimensions (x : Schedule) :=
  let g := x.point
  let n := MM.Bank.repeated x.base g.full
  let z := MM.Bank.repeated x.base g.half
  let p := MM.Bank.repeated x.base g.hits
  let q := MM.Bank.repeated x.base g.room
  let l := MM.Bank.repeated x.base g.depth
  let s := MM.Bank.repeated x.base g.slab
  let a := MM.Bank.repeated x.base g.scan
  let t := MM.Bank.repeated x.base g.batch
  let k := MM.Bank.repeated x.base g.pull
  let y := Sizes.mk n.value z.value p.value q.value l.value s.value a.value t.value k.value
  MM.Result.mk y (3+4*(2+1+1)+(1+1+1+1+1)+4*(2+1+1)+9*(2+1)+n.cost+z.cost+
    p.cost+q.cost+l.cost+s.cost+a.cost+t.cost+k.cost+9+1)

theorem dimensions_value (x : Schedule) :
    (dimensions x).value = plan x.point x.base := by
  simp [dimensions,plan,MM.Bank.repeated_eq]

theorem dimensions_cost (x : Schedule) :
    (dimensions x).cost ≤ 700*x.point.granularity+120 := by
  have := x.point.ok
  simp only [dimensions,MM.Bank.repeated_eq,Shape.pull,Shape.batch,Shape.slab,Shape.scan,
    Shape.hits,Shape.half,Shape.depth,Shape.room,Shape.full]
  omega

structure Balanced (a : Sizes) : Prop where
  positive : 0 < a.bulk
  top : 0 < a.levels
  localPos : 0 < a.localRank
  successesPos : 0 < a.successes
  high : a.globalRank ≤ a.capacity
  slabs : a.side*a.levels = a.capacity
  lines : a.trail*a.successes = a.capacity
  grouped : a.group*a.levels = a.trail
  batch : a.bulk*a.levels = a.group
  depth : a.levels ≤ a.localRank
  rank : a.localRank ≤ a.globalRank

/-- Ordinary schedules use exact square ranks.  Wider pending buffers and
different choices of the diagonal lane count are permitted by Balanced. -/
structure SquareRanks (a : Sizes) : Prop where
  half : a.globalRank*a.globalRank = a.capacity
  square : a.localRank*a.localRank = a.successes

theorem plan_square (g : Shape) (b : ℕ) : SquareRanks (plan g b) := by
  obtain ⟨_,_,_,_,_,s,r⟩ := g.dimensions
  constructor <;> simp only [plan,←pow_add,←two_mul]
  · rw [s]
  · rw [r]

theorem plan_balance (g : Shape) {b : ℕ} (p : 0 < b) : Balanced (plan g b) := by
  obtain ⟨u,_,_,_,d,s,r⟩ := g.dimensions
  obtain ⟨v,z,t,k,_⟩ := g.cancel
  constructor <;> simp only [plan]
  · positivity
  · positivity
  · positivity
  · positivity
  · exact Nat.pow_le_pow_right p (by omega)
  · rw [← pow_add,v]
  · rw [← pow_add,z]
  · rw [← pow_add,t]
  · rw [← pow_add,k]
  · exact Nat.pow_le_pow_right p d
  exact Nat.pow_le_pow_right p (by omega)

theorem dimensions_balance {x : Schedule} (p : 0 < x.base) : Balanced (dimensions x).value := by
  rw [dimensions_value];exact plan_balance _ p

end Curve

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
