import FastLDMI.Blocking.Pipe.Tree.Flip

/-! Cost includes the mask copy and the amortized value of the physical update buffer. -/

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

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

def potential (C q : ℕ) (z : Physical N K) := banked C N q z.table

theorem potential_eq (x : Extends z₀ z₁ b) : potential C q z₁ = potential C q z₀ := by
  simp [potential,banked,x.depth]

theorem flip_price (a : Permit θ N q C) (z : Arrayed z₀ A p q) (n : U.Nonempty) :
    (flip θ q z₀ U).cost + potential C q (flip θ q z₀ U).value.1 ≤
      potential C q z₀ + 3100*C*(N*q*U.card) := by
  have r : (mask (flags U).value).Nonempty := by rwa [flags_value]
  have v := Physical.pivot_time a r z.room
  rw [flags_value] at v
  have b := Nat.le_mul_of_pos_right (N*q) (card_pos.mpr n)
  have t := Nat.le_mul_of_pos_right N a.root_pos
  have f := Nat.le_mul_of_pos_left (N*q*U.card) a.charge
  have y := a.positive
  simp only [flip,flags_time,potential]
  rw [show 3100*C*(N*q*U.card) = 3000*C*(N*q*U.card) + 100*(C*(N*q*U.card)) by ring]
  scalar_charges

theorem Drawn.inside (w : Drawn g A S ll X u v F l₀ r₀ P i j)
    (l : Below p S) (e : Below p (zones (ll++[X]))) :
    Below p (pivotMask S P (casesOf ll) id u v i j) := by
  intro t h
  rcases mem_union.mp (w.cut.domain h) with m|m
  · exact l _ (show t ∈ S from (insert_subset w.source₁
      (singleton_subset_iff.mpr w.source₂) : ({i,j} : Finset (Fin N)) ⊆ S) m)
  exact e _ m

end
end FastLDMI.Blocking.Tree
