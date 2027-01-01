import FastLDMI.Tier.Inventory.Deposit

/-! # Bounds for simultaneous disjoint writes -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Inventory
open Polar Arbor Batch
noncomputable section

variable {V K U : Type} [DecidableEq V] [Fintype V]
  {C D L R : V → Prop} {Y Z : Bin V K} {d : Disk V K}
  {i j h : V} {m a b p q : ℕ}

variable {x : Deck V K} {v : Frame V K} {F : Draft V K} {r : Axis V}
    {n : ℕ} {e : V ≃ Fin n}


variable {S : Finset V}

def classOf (x : Deck V K) (S : Finset V) : V → Prop := fun i => x.group i ∈ S

def Compatible (x : Deck V K) (Y : Bin V K) :=
  ∀ i j, Y.owner i = some j → x.group i = x.group j

def sumSize (x : Deck V K) (S : Finset V) := ∑ h ∈ S, size (x.part h)
def sumSquare (x : Deck V K) (S : Finset V) := ∑ h ∈ S, (size (x.part h))^2

section
omit [Fintype V]

theorem class_insert (x : Deck V K) (a : h ∉ S) :
    DisjointUnion (classOf x (insert h S)) (x.part h) (classOf x S) := by
  exact ⟨fun i => mem_insert,fun i (v : x.group i = h) (r : x.group i ∈ S) => a (v ▸ r)⟩

theorem Compatible.cl (t : Compatible x Y) (S : Finset V) :
    Closed C Y (classOf x S) := by
  intro i j _ p
  simp only [classOf,t i j p]

theorem Compatible.part (t : Compatible x Y) (h : V) :
    Closed C Y (x.part h) := by
  intro i j _ p
  rw [Deck.part,Deck.part,t i j p]
end

omit [DecidableEq V] in
theorem size_max (C : V → Prop) : size C ≤ Fintype.card V := card_le_univ _

theorem size_union (w : DisjointUnion C L R) : size C = size L + size R := by
  classical
  unfold size
  have p : univ.filter C = univ.filter L ∪ univ.filter R := by
    ext i
    simp [w.1]
  have d : Disjoint (univ.filter L) (univ.filter R) := by
    apply disjoint_left.mpr
    intro i x y
    exact w.2 _ (mem_filter.mp x).2 (mem_filter.mp y).2
  rw [p,card_union_of_disjoint d]

theorem total (x : Deck V K) (S : Finset V) : size (classOf x S) = sumSize x S := by
  induction S using Finset.induction_on with
  | empty =>
    classical
    simp [size,sumSize,classOf]
  | @insert i S a ih =>
    rw [size_union (class_insert x a),ih,sumSize,sumSize,sum_insert a]

theorem squares (x : Deck V K) (S : Finset V) : sumSquare x S ≤ (sumSize x S)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [sumSquare,sumSize]
  | @insert i S a ih =>
    unfold sumSquare sumSize at *
    rw [sum_insert a,sum_insert a,add_sq]
    omega

theorem sum_le (x : Deck V K) (S : Finset V) : sumSquare x S ≤ (Fintype.card V)^2 := by
  refine (squares x S).trans (Nat.pow_le_pow_left ?_ _)
  rw [← total]
  exact size_max _

theorem count (large : ∀ h ∈ S, m ≤ size (x.part h)) : m*S.card ≤ Fintype.card V := by
  have p : m*S.card = ∑ _h ∈ S, m := by simp [mul_comm]
  rw [p]
  exact (sum_le_sum large).trans ((total x S).symm.trans_le (size_max _))

theorem limited (large : ∀ h ∈ S, m ≤ size (x.part h)) (n : Fintype.card V ≤ m^2)
    (a : 0 < m) : S.card ≤ m := by
  rw [pow_two] at n
  exact Nat.le_of_mul_le_mul_left ((count large).trans n) a
end
end FastLDMI.Tier.Inventory
