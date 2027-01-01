import FastLDMI.Blocking.Pipe.Tree.Settle

/-! Circuit installation appends the new interval while preserving all earlier coefficient columns. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

namespace Group

structure Arrayed (z : Physical N K) (A : Sq K N) (p q : ℕ) : Prop where
  originals : Originals z p
  room : z.table.pending.length ≤ q
  rep : z.Represents A

structure Extends (z z' : Physical N K) (b : ℕ) : Prop where
  depth : z'.table.pending.length = z.table.pending.length
  keep : ∀ i : Fin N, i.val < b → ∀ w, z.Holds i w → z'.Holds i w

variable {z₂ : Physical N K} {p : ℕ}

theorem Extends.refl (z : Physical N K) (b : ℕ) : Extends z z b :=
  ⟨rfl,fun _ _ _ y => y⟩

theorem Extends.trans (e : Extends z₀ z₁ b) (v : Extends z₁ z₂ t) (r : b ≤ t) :
    Extends z₀ z₂ b :=
  ⟨v.depth.trans e.depth,fun i n w h => v.keep i (n.trans_le r) w (e.keep i n w h)⟩

theorem Extends.originals (e : Extends z₀ z₁ b) (r : p ≤ b) (d : Originals z₀ p) :
    Originals z₁ p := fun i n => e.keep _ (n.trans_le r) _ (d i n)

theorem Stored.extend (e : X.Stored z₀) (v : Extends z₀ z₁ b)
    (y : X.bound ≤ b) (r : b ≤ N) (z : X.Support X.base) (f : X.Suits g A k) :
    X.Stored z₁ :=
  fun i n => v.keep _ ((address_le (y.trans r) z f n).trans_le y) _ (e i n)

def draw (X : Group N K) (z : Physical N K) := Physical.paint z X.circuit X.stamp

theorem draw_keep (z : Physical N K) (f : X.Suits g A k) :
    Extends z (X.draw z).value X.base :=
  ⟨Physical.paint_length _ _ _,fun i n w => Physical.paint_keep f.good
    (.inl (lt_trans n (Nat.lt_succ_self _)))⟩

end Group

end
end FastLDMI.Blocking.Tree
