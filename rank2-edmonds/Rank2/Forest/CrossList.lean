import Rank2.Forest.Examine

/-!
# Listing all crossing partners in quadratic work
A position within a pair of components is inspected exactly once.
An absent label certifies every position of that ordered pair.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Archive
open Internal Circuit Space
open scoped Classical

variable {m p w h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {O : Memory m p} {C : Mid m K} {b : Right m K}
    {A : Wire} {g : Gauge K} {x : A K}
    {z : Bank A (Line m) (Line m)} {a : Bank A (Line m) Unit}

abbrev Position (O : Memory m p) (i j : O.nodes) :=
  WithinLine (O.forest.set i) × WithinLine (O.forest.set j)

abbrev Positions (O : Memory m p) :=
  ∀ i j, Option (Position O i j)

def place (O : Memory m p) (a : Bank A (Line m) Unit)
    (z : Bank A (Line m) (Line m)) (i j : O.nodes) : Select A (Option (Position O i j)) :=
  if i = j then .label none
  else examineGrid (columnKey ∘ coord) (columnKey ∘ coord) (fun t : Position O i j =>
    ratioCell a z (O.forest.inPivot i) (coord t.1) (coord t.2))

def Value (O : Memory m p) (C : Mid m K) (b : Right m K)
    (i j : O.nodes) (t : Position O i j) :=
  residual b (O.forest.inPivot i) (C*O.forest.Q C b) (coord t.1) (coord t.2)

def Placed (O : Memory m p) (C : Mid m K) (b : Right m K) (i j : O.nodes) :
    Option (Position O i j) → Prop
  | none => ¬ O.forest.crosses C b (O.forest.inPivot i) i j
  | some t => i ≠ j ∧ Value O C b i j t ≠ 0

def pairPrice (O : Memory m p) (w : ℕ) (i j : O.nodes) :=
  count (O.forest.set i) * (count (O.forest.set j) * (4*(4*w+7)))

theorem placed (ha : Delivers g a x b w h) (hz : Delivers g z x (C*O.forest.Q C b) w h)
    (i j : O.nodes) :
    Selects g (place O a z i j) x (Placed O C b i j) (pairPrice O w i j) (4*h+7) := by
  unfold place
  split
  · next he => exact Selects.label (fun hh => hh.1 he)
  next he =>
  have hp := examined_grid (columnKey ∘ coord) (columnKey ∘ coord) (f := Value O C b i j) (c := fun t : Position O i j =>
      ratioCell a z (O.forest.inPivot i) (coord t.1) (coord t.2))
    (fun t => ratio_read ha hz _ _ _)
  unfold Position at hp
  rw [Fintype.card_prod,coord_size,coord_size] at hp
  refine (hp.change ?_).weaken ?_ le_rfl
  · rintro (_|t) ht
    · rintro ⟨_,⟨k,hk⟩,⟨l,hl⟩,hi,hj,hn⟩
      exact hn (ht ((⟨k,hi⟩,hk),(⟨l,hj⟩,hl)))
    · exact ⟨he,ht⟩
  · unfold pairPrice
    exact le_of_eq (by ring)

def listAll (O : Memory m p) (a : Bank A (Line m) Unit)
    (z : Bank A (Line m) (Line m)) : Select A (Positions O) :=
  (Flow.collect (fun r : O.nodes × O.nodes => place O a z r.1 r.2)).bind fun d =>
    .label (fun i j => d (i,j))

def Listed (O : Memory m p) (C : Mid m K) (b : Right m K) (l : Positions O) :=
  ∀ i j, Placed O C b i j (l i j)

theorem listed (ha : Delivers g a x b w h) (hz : Delivers g z x (C*O.forest.Q C b) w h) :
    Selects g (listAll O a z) x (Listed O C b) (m*(m*(4*(4*w+7)))) (4*h+7) := by
  have ht := Selects.collect
    (F := fun r : O.nodes × O.nodes => place O a z r.1 r.2)
    (U := fun r => Placed O C b r.1 r.2)
    (v := fun r => pairPrice O w r.1 r.2)
    (fun r => placed ha hz r.1 r.2)
  rw [Fintype.sum_prod_type] at ht
  refine (ht.map (R:=Listed O C b) (k:=fun d i j => d (i,j))
    (fun _ hv i j => hv (i,j))).weaken ?_ le_rfl
  unfold pairPrice
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  have hm := total_count_le _ O.cover.apart
  exact Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hm)

end Rank2.Forest.Archive
