import FastLDMI.Blocking.Pipe.Tree.Clip

/-! Validity of a stack over one current pivot and its scratch matrix. -/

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

structure Habitat (g : Fin N → Fin N) (A B : Sq K N) (k p q : ℕ)
    (z : Physical N K) (S : Finset (Fin N)) (ll : List (Group N K)) (b : ℕ) : Prop where
  clean : Arms.Clean g A (zones ll)
  chain : March g A (zones ll) (sites ll) ∅
  alt : Alt B
  physical : Below p S
  disjoint : Disjoint S (zones ll)
  array : Arrayed z A p q
  stock : Stock g A B k p z ll
  placed : Placed p b ll
  le : b ≤ N
  height : N ≤ 2^k
  rank : q ≤ N

theorem Stock.summary (a : Stock g A B k p z₀ ll)
    (m : March g A (zones ll) (sites ll) ∅) : mass ll = (zones ll).card := by
  induction ll with
  | nil => rfl
  | cons X l ih =>
    obtain ⟨T,_,_,c,d⟩ := m.step
    obtain rfl := at_end d
    rw [mass_cons,(a X (.head _)).suits.size,ih (fun _ j => a _ (.tail _ j)) d,zones_cons,
      card_union_of_disjoint c.disjoint]

theorem Worn.even (v : Worn g A B k p z₀ X) : X.size % 2 = 0 := by
  rw [v.suits.size]
  exact v.suits.flag.active.whole.even v.suits.flag.clean.binary

theorem Worn.minimum (v : Worn g A B k p z₀ X) : 2 ≤ X.size := by
  have e := v.even
  have y : 0 < X.size := Nat.succ_pos _
  omega

theorem Habitat.below (a : Habitat g A B k p q z₀ S ll b) : Below p (zones ll) := by
  intro i v
  obtain ⟨X,e,z⟩ := mem_zones.mp v
  exact (a.stock _ e).support i z

end
end FastLDMI.Blocking.Tree
