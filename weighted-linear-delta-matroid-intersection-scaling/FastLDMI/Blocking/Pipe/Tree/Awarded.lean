import FastLDMI.Blocking.Pipe.Tree.TradeJoin

/-! Committing the recovered physical mask consumes exactly two current terminals. -/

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

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

variable {s : Sheet N} {items : List (Record N K)}

def realized (ll : List (Group N K)) (S P : Finset (Fin N)) (u v : Fin N) :=
  Route.mark (casesOf ll) S P u v

theorem occupied_eq :
    occupied ll S P u v i j = ({i,j} ∪ realized ll S P u v) := rfl

theorem Drawn.price (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (a : Flipped A (occupied ll S P u v i j) p q z₀ z₁ pkt)
    (c : Disjoint S (zones (ll++[X]))) :
    Trade g A S (zones (ll++[X])) {i,j} (realized ll S P u v) (Patch.corrected A pkt) :=
  ⟨d.clean.alt,a.alt,c,insert_subset d.source₁ (singleton_subset_iff.mpr d.source₂),
    d.result.1.1,card_pair d.two,d.result.1.2.1,a.pivot⟩

theorem Drawn.term (d : Drawn g A S ll X u v F l₀ r₀ P i j) : S \ P = S \ {i,j} := by
  rw [← d.terms]
  ext;simp

theorem Drawn.occupation (d : Drawn g A S ll X u v F l₀ r₀ P i j) :
    (occupied ll S P u v i j).Nonempty := by
  rw [occupied_eq];exact (insert_nonempty ..).mono subset_union_left

theorem Drawn.card (d : Drawn g A S ll X u v F l₀ r₀ P i j) :
    (occupied ll S P u v i j).card = 2+(realized ll S P u v).card := by
  have c : Disjoint ({i,j} : Finset (Fin N)) (realized ll S P u v) :=
    d.singles.symm.mono_right d.result.1.1
  rw [occupied_eq,card_union_of_disjoint c,card_pair d.two]

end
end FastLDMI.Blocking.Tree
