import FastLDMI.Meter.Top

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

variable {n : ℕ}

theorem prune_eq (n : ℕ) (t : Twig V K) (h : V) (u : i ∈ C) (j : V) :
    depth i j (prune n C t) = min (depth i j t) (rank C (single h t) i n.succ) := by
  induction t generalizing C h with
  | point | pair =>
    rw [prune,depth,min_eq_left (rank_nonneg ..)]
  | fork l f b a ih =>
    rw [prune]
    by_cases s : n < C.card
    · rw [if_pos s,depth,depth,
        rank_extend (Nat.succ_pos n) s (le_max_left 0 l) (lift_fork C h l f b a) u]
      by_cases r : b.m i = b.m j
      · rw [if_pos r,if_pos r,
          ih (b.m i) (C:=group C b.m (b.m i)) (b.m i) (mem_filter.mpr ⟨u,rfl⟩),
          rank_group (Store.mk b a) u _ (Nat.succ_pos n)]
        omega
      rw [if_neg r,if_neg r]
      have := rank_nonneg C (Store.mk b a) i n.succ
      omega
    rw [if_neg s,depth,rank_too_large (k:=n.succ) (by omega),
      min_eq_right (depth_nonneg ..)]

theorem top_joint (n : ℕ) (x : Store V K) (a : i ∈ C) (j : V) :
    joint (top n C x) i j = min (joint x i j) (rank C x i n.succ) := by
  change (if x.m i = x.m j then depth i j
    (prune n (group C x.m (x.m i)) (x.nodes (x.m i))) else 0) = _
  rw [joint]
  split
  · rw [prune_eq (C:=group C x.m (x.m i)) n _ (x.m i) (mem_filter.mpr ⟨a,rfl⟩),rank_group x a _ (Nat.succ_pos n)]
  exact (min_eq_left (rank_nonneg ..)).symm

theorem top_height (n : ℕ) (x : Store V K) (a : i ∈ C) :
    joint (top n C x) i i = rank C x i n.succ := by
  rw [top_joint n x a,min_eq_right (rank_cap ..)]

theorem Shift.top (n : ℕ) (s : 0 ≤ u) (z : Shift C x y u) :
    Shift C (Meter.top n C x) (Meter.top n C y) u := by
  intro i a j b
  rw [top_joint n y a,top_joint n x a]
  have := rank_shift (Nat.succ_pos n) s z a
  have := z i a j b
  omega

theorem Lift.top (s : 0 ≤ u) (z : Lift C x y u) (b : n < C.card) :
    Lift C (Meter.top n C x) (Meter.top n C y) u := by
  intro i a j r
  rw [top_joint n y a,top_joint n x a,
    rank_extend (Nat.succ_pos n) b s z a,z i a j r]
  omega


end
end FastLDMI.Meter
