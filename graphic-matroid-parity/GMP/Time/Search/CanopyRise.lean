import GMP.Time.Search.CanopyMaintain

/-!
# Ancestors and depth in a persistent history
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

namespace Tree

variable {p : Tree} {v : Plan} {i j k : ℕ}

namespace Proper

variable (w : p.Proper)
include w

theorem origin : p.depth 0 = 0 := by rw [depth,w.zero]; rfl
theorem sentinel : p.parent 0 = 0 := by rw [Tree.parent,w.zero]; rfl

theorem depth_zero (a : i < p.count) : p.depth i = 0 ↔ i = 0 := by
  by_cases q : i = 0
  · simp [q,w.origin]
  rw [w.rank _ ⟨Nat.pos_of_ne_zero q,a⟩]
  omega

theorem shrink (a : i < p.count) : p.depth (p.parent i) = p.depth i - 1 := by
  by_cases q : i = 0
  · rw [q,w.sentinel,w.origin]
  rw [w.rank _ ⟨Nat.pos_of_ne_zero q,a⟩]
  omega

theorem distance (a : i < p.count) (k : ℕ) : p.depth (p.up i k) = p.depth i - k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up,w.shrink (w.closed.up a k),ih]; omega

theorem last (a : i < p.count) (k : ℕ) : p.up i k = 0 ↔ p.depth i ≤ k := by
  rw [← w.depth_zero (w.closed.up a k),w.distance a,Nat.sub_eq_zero_iff_le]

theorem ancestor (a : i < p.count) (u : j < p.depth i) : p.node (p.up i j) :=
  ⟨Nat.pos_of_ne_zero (fun z => u.not_ge ((w.last a _).mp z)),w.closed.up a _⟩

theorem root_depth : p.depth 1 = 1 := by
  rw [w.rank _ w.at_root,w.root_parent,w.origin]

theorem top (a : p.node i) : p.up i (p.depth i - 1) = 1 := by
  have d : 0 < p.depth i := Nat.pos_of_ne_zero (fun e => a.1.ne' ((w.depth_zero a.2).mp e))
  apply w.root _ (w.ancestor a.2 (show p.depth i-1 < p.depth i by omega))
  rw [← up]
  exact (w.last a.2 _).mpr (by omega)

theorem path_inj (a : i < p.count) {u v : ℕ} (j : u < p.depth i) (k : v < p.depth i)
    (e : p.up i u = p.up i v) : u = v := by
  have q := congrArg p.depth e
  rw [w.distance a,w.distance a] at q
  omega

theorem same_ancestors (a : i < p.count) (v : Plan) (j n : ℕ) :
    (p.split j v).up i n = p.up i n := by
  induction n with
  | zero => rfl
  | succ n h => rw [up,h,parent_old (w.closed.up a n),up]

end Proper

end Tree

end GMP.Search.Canopy

