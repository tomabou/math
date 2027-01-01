import FastLDMI.Blocking.Pipe.Tree.Expand

/-! Regularity, strictly decreasing nonleaf sizes, exact bounds and paid cost. -/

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

structure Expanded (axis : Axis (Fin N)) (g : Fin N → Fin N) (A B : Sq K N)
    (k p q b : ℕ) (S : Finset (Fin N)) (z₀ : Physical N K)
    (ll : List (Group N K)) (z₁ : Physical N K) (m : ℕ) : Prop where
  run : Expand axis g B k S b z₀ ll (b+S.card) z₁ m
  slots : Placed b (b+S.card) ll
  march : March g A S (sites ll) ∅
  total : mass ll = S.card
  extend : Extends z₀ z₁ b
  array : Arrayed z₁ A p q
  stock : Stock g A B k p z₁ ll
  time : m ≤ expense k * (N+1) * (S.card+1)
  balanced : 2 < S.card → ∀ X ∈ ll, 2*X.size ≤ S.card

theorem expand (axis : Axis (Fin N)) (y : N ≤ 2^k) (z : Alt B)
    (a : Arrayed z₀ A p q) (m : p ≤ b) (u : q ≤ N)
    (s : Below p S) (r : b+S.card ≤ N)
    (f : Arms.Clean g A S) (v : Arms.Agree A B S) :
    ∃ ll z₁ n, Expanded axis g A B k p q b S z₀ ll z₁ n := by
  have e : S.card ≤ 2^k := (card_le_univ S).trans (by simpa using y)
  obtain ⟨D,t,i,o,w⟩ := DNS.fresh axis (f.congr z v) e
  obtain ⟨ll,z₁,n,d⟩ := supply axis y z a m u s r f (o.march.congr v.symm) v
  have j : Slice g B S (sites ll) := d.same.symm ▸ o
  refine ⟨ll,z₁,_,.run (enumerate_spec _ _).1 i d.load,d.slots,j.march.congr v.symm,
    d.total,d.extend,d.array,d.stock,expandTime axis d.time w,?_⟩
  intro h X l
  rw [(d.stock _ l).suits.size]
  exact j.small h (List.mem_map.mpr ⟨_,l,rfl⟩)

end
end FastLDMI.Blocking.Tree
