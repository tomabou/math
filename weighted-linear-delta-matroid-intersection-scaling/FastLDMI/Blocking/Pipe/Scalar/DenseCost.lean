import FastLDMI.Blocking.Pipe.Scalar.Tiles

/-! All three panel sizes are bounded by the pairwise sums of exponents. Every copy, address operation and scalar addition is included. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

structure Enough (a j k t : ℕ) : Prop where
  output : a+j ≤ t
  left : a+k ≤ t
  right : k+j ≤ t

structure TileRule (s : MM.Seed) (b A B H P : ℕ) : Prop where
  area : A*B ≤ P
  work : 1 ≤ P
  run : ∀ {V W K : Type} [Field K] (u : Buffer V W K) (rs : List V) (cs : List W),
    rs.length ≤ A → cs.length ≤ B → u.pending.length ≤ H →
    (tile s b u rs cs).value = (fun p z => u.value (rs.get p) (cs.get z)) ∧
    (tile s b u rs cs).cost ≤ P

theorem enough_rule (h : Enough a j k t) (v : Curve.Verified s a j k t C) (bp : 0 < b) :
    TileRule s b (b^a) (b^j) (b^k) ((C+2000)*b^(t+1)) := by
  have u : b^a*b^j ≤ b^(t+1) := by
    rw [←pow_add]; exact Nat.pow_le_pow_right bp (h.output.trans (Nat.le_succ _))
  have w : 1 ≤ b^(t+1) := one_le_pow₀ bp
  refine ⟨u.trans (Nat.le_mul_of_pos_left _ (by omega)),
    w.trans (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
  intro V W K inst f rs cs r c q
  classical
  obtain ⟨e,p⟩ := tile_cost f rs cs v bp r c q
  refine ⟨e,p.trans ?_⟩
  have y := (Nat.mul_le_mul r c).trans u
  have y₁ : rs.length*f.pending.length ≤ b^(t+1) := (Nat.mul_le_mul r q).trans (by
    rw [←pow_add];exact Nat.pow_le_pow_right bp (h.left.trans (Nat.le_succ _)))
  have y₂ : f.pending.length*cs.length ≤ b^(t+1) := (Nat.mul_le_mul q c).trans (by
    rw [←pow_add];exact Nat.pow_le_pow_right bp (h.right.trans (Nat.le_succ _)))
  have o := h.output
  have z := h.right
  have tr := r.trans (Nat.pow_le_pow_right bp (by omega : a ≤ t+1))
  have tc := c.trans (Nat.pow_le_pow_right bp (by omega : j ≤ t+1))
  have tq := q.trans (Nat.pow_le_pow_right bp (by omega : k ≤ t+1))
  rw [Nat.add_mul]
  omega

theorem enough_columns (g : Curve.Shape) :
    Enough g.full g.pull g.half g.columnPrice := by
  have := g.ok
  constructor <;> simp only [Curve.Shape.columnPrice,Curve.Shape.pull,Curve.Shape.batch,Curve.Shape.scan,Curve.Shape.depth,Curve.Shape.hits,Curve.Shape.full,Curve.Shape.half,Curve.Shape.room] <;> omega

theorem enough_pointers (g : Curve.Shape) :
    Enough g.scan g.batch g.half g.checkPrice := by
  have := g.ok
  constructor <;> simp only [Curve.Shape.checkPrice,Curve.Shape.batch,Curve.Shape.scan,Curve.Shape.depth,Curve.Shape.hits,Curve.Shape.full,Curve.Shape.half,Curve.Shape.room] <;> omega

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
