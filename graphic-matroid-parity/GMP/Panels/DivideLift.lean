import GMP.Panels.DivideRoad
import GMP.Panels.Path

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

open UMP.Shell.Chain

variable {R : Type} [DecidableEq R] [Fintype R] {M : Matrix (V I R) (V I R) Bit}
  {U : Finset (V I R)}

variable {L : V I R → ℕ} {k : ℕ} {B : Board X} {z : V I R → X}

structure Lift (M : Matrix (V I R) (V I R) Bit) (L : V I R → ℕ)
    (k : ℕ) (B : Board X) (z : V I R → X) : Prop where
  origin : ∀ x, L x = 0 → B.level (z x) = 0 ∧ B.source (z x) = true
  center : ∀ i, L (inl i) = k+1 → B.root (z (.inl i)) (z (.inr (.inl i)))
  fold : ∀ x, 0 < L x → L x ≤ k → z (mate x) = z x
  edge : ∀ x y, L y ≤ k → L x + L y = 2*k+1 → B.A (z x) (z y) = M x y

namespace Road

variable (W : Road M L k) (f : Lift M L k B z)
include W f

omit [DecidableEq X] [Fintype X] in
theorem compare {p q : V I R × V I R} {j : ℕ} (bound : j ≤ k)
    (high : Lane L (2*k+1-j) p) (low : Lane L j q) :
    UMP.Root.Cross (B.A (z p.1)) (B.A (z p.2)) (z q.1) (z q.2) := by
  have hit := W.minor bound high low
  obtain ⟨l,r,_⟩ := high
  obtain ⟨u,v,_⟩ := low
  unfold UMP.Root.Cross
  rw [f.edge _ _ (u.le.trans bound) (by omega),f.edge _ _ (v.le.trans bound) (by omega),
      f.edge _ _ (v.le.trans bound) (by omega),f.edge _ _ (u.le.trans bound) (by omega)]
  exact hit

omit [DecidableEq X] [Fintype X] in
theorem path : ∃ p : B.Path (k+1), B.root (p.pair (k+1)).1 (p.pair (k+1)).2 := by
  obtain ⟨i,top⟩ := W.center
  have lane (d : ℕ) (hd : d ≤ k) := W.pair_at (j := d) (by omega)
  choose p good using lane
  let s : ℕ → X × X := fun d =>
    if hd : d ≤ k then (z (p d hd).1,z (p d hd).2)
    else (z (inl i),z (inr (inl i)))
  have cross (d : ℕ) (hd : d < k+1) :
      UMP.Root.Cross (B.A (s (d+1)).1) (B.A (s (d+1)).2) (s d).1 (s d).2 := by
    have le : d ≤ k := by omega
    have low := good d le
    simp only [s,dite_eq_left le]
    by_cases upper : d+1 ≤ k
    · rw [dite_eq_left upper]
      have nxt := good (d+1) upper
      have t := W.compare f le (W.reverse nxt) low
      dsimp only at t
      rw [f.fold _ (by rw [nxt.1]; omega) (nxt.1.le.trans upper),
        f.fold _ (by rw [nxt.2.1]; omega) (nxt.2.1.le.trans upper)] at t
      exact t
    rw [dite_eq_right upper]
    have grade : 2*k+1-d = k+1 := by omega
    exact W.compare f le (p := (inl i,inr (inl i))) (grade.symm ▸ top) low
  have start := good 0 (Nat.zero_le _)
  have roots : B.level (s 0).1 = 0 ∧ B.level (s 0).2 = 0 ∧
      B.source (s 0).1 = true ∧ B.source (s 0).2 = true := by
    simp only [s,dite_eq_left (Nat.zero_le _)]
    exact ⟨(f.origin _ start.1).1,(f.origin _ start.2.1).1,
      (f.origin _ start.1).2,(f.origin _ start.2.1).2⟩
  have ne : (s 0).1 ≠ (s 0).2 := by
    intro eq
    have t := cross 0 (Nat.succ_pos _)
    exact t (by rw [eq])
  refine ⟨⟨s,⟨roots.1,roots.2.1,roots.2.2.1,roots.2.2.2,ne⟩,cross⟩,?_⟩
  simp only [s,dite_eq_right (Nat.not_succ_le_self _)]
  exact f.center i top.1

end Road

end GMP.Panels.Subdivision
