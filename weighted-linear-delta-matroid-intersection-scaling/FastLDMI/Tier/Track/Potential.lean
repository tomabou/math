import FastLDMI.Tier.Track.Child

/-! # A constant-size potential for the two exposed prices

For an ordinary axis of price x the potential of price p records the
number of endpoints of a closed interval still able to encounter x.
The second price is c - p. No tracing or ordering of representatives
is needed, since the sum of the potentials is invariant under a swap.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

variable {c x y d : ℤ} {M : ℕ} {C S₀ : Finset V} {m m' : V → V} {w : V → ℤ}

def side (p x : ℤ) : ℕ := if p < x then 2 else if p = x then 1 else 0

def toll (c p x : ℤ) : ℕ := side p x + side (c-p) x

theorem side_le (p x : ℤ) : side p x ≤ 2 := by unfold side; split_ifs <;> omega

theorem toll_le (c p x : ℤ) : toll c p x ≤ 4 :=
  Nat.add_le_add (side_le _ _) (side_le _ _)

theorem toll_swap (c p x : ℤ) : toll c (c-p) x = toll c p x := by
  rw [toll,toll,sub_sub_cancel,Nat.add_comm]

theorem toll_drop (b : 0 < l) (c p x : ℤ) :
    toll c (p+l) (x-l) + (if p ≤ x ∧ x ≤ p+2*l then 1 else 0) ≤ toll c p x := by
  have k : side (c-(p+l)) (x-l) = side (c-p) x := by
    unfold side
    split_ifs <;> omega
  rw [toll,toll,k,Nat.add_right_comm]
  apply Nat.add_le_add_right
  unfold side
  split_ifs <;> omega

def cell (m : V → V) (i : V) := univ.filter fun j => m i = m j

theorem mem_cell : i ∈ cell m j ↔ m j = m i := by simp [cell]

theorem self_cell : i ∈ cell m i := mem_cell.mpr rfl

theorem cell_eq (e : m i = m j) : cell m i = cell m j := by
  ext k
  rw [mem_cell,mem_cell,e]

theorem cell_disjoint (e : m i ≠ m j) : Disjoint (cell m i) (cell m j) :=
  disjoint_left.mpr fun _ a b => e ((mem_cell.mp a).trans (mem_cell.mp b).symm)

def reserve (M : ℕ) (m : V → V) (i : V) := min M (cell m i).card

def latent (D : Finset V) (w : V → ℤ) (M : ℕ) (m : V → V) (q : V → ℤ) (i : V) :=
  if (cell m i).card < M ∧ (D ∩ cell m i).Nonempty
  then toll (cost w (D ∩ cell m i)) (q (m i)) (q i) else 0

theorem latent_le : latent D w M m q i ≤ 4 := by
  unfold latent
  split
  · exact toll_le ..
  exact Nat.zero_le _

def incidence (q : V → ℤ) (h : V) (l : ℤ) (i : V) : ℕ :=
  if q h ≤ q i ∧ q i ≤ q h + 2*l then 1 else 0

def occur (D : Finset V) (M : ℕ) (C : Finset V) (q : V → ℤ) (h : V) (l : ℤ) : ℕ :=
  if C.card < M ∧ (D ∩ C).Nonempty then ∑ i ∈ C, incidence q h l i else 0

theorem inc_le : incidence q h l i ≤ 1 := by unfold incidence; split <;> decide


end
end FastLDMI.Tier.Track
