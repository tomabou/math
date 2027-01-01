import FastLDMI.Audit.PrivateBatch.Segment
import FastLDMI.Audit.CellOrigin.Summit

/-! # Exact per-pivot difference with a witness in its tape -/

open LDMI Matrix
namespace FastLDMI.Audit.PrivateBatch
open CellOrigin CellOrigin.Isolated Arbor Unroll Tier Tier.Install Replay Polar
noncomputable section

variable {V K A B : Type} [DecidableEq V] [Field K] {k : ℕ}

variable [DecidableEq K]
open Fold Conjugate

theorem at_update (v : Axis V) (M : ℕ) (T : MM.Kernels) (s : Fin k → Event V K)
    (Y : Stripe V K) (D : Finset V) (x : List (Event V K)) (A : Matrix V V K)
    (p : Prefer.Packet V K k) :
    Found v K (Isolated.update v M T s Y D x A p) (Reframe.update v M T s Y D x A p) := by
  unfold Isolated.update Reframe.update
  apply Found.prepend; intro y
  apply Found.prepend; intro a
  apply Found.prepend; intro B
  exact at_replay v T s Y a y B

theorem at_launch (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (s : Fin k → Event V K) (x : List (Event V K)) (y : Stripe V K) (p : V → V)
    (A B : Matrix V V K) (D : Finset V) (L : Matrix V V K) :
    Found v K (Isolated.launch v M T pos s x y p A B D L)
      (Reframe.launch v M T pos s x y p A B D L) := by
  unfold Isolated.launch Reframe.launch
  apply Found.prepend; intro e
  apply Found.prepend; intro b
  apply Found.prepend; intro W
  apply Found.prepend; intro Y
  exact at_update v M T s Y D x L W

theorem at_run (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (p : V → V) (A B : Matrix V V K) (D : Finset V) (X : Store V K) (L : Matrix V V K) :
    Found v K (Isolated.run v M T pos p A B D X L) (Reframe.run v M T pos p A B D X L) := by
  unfold Isolated.run Reframe.run Reframe.tape
  apply Found.prepend; intro x
  apply Found.prepend; intro y
  apply Found.prepend; intro l
  apply Found.prepend; intro s
  exact at_launch v M T pos s l y p A B D L

open LDMI.Check Global Global.Marked
variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

theorem at_pivot (kern : MM.Kernels) (v : Axis (Axes T I)) (M R : ℕ) (pos : 0 < v.len)
    (X : Store (Axes T I) K) (G : Square T I K) (B : Mat (Axes T I) K)
    (l : Finset T) (p : Pay T I) (A : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (q : Pay T I) :
    Found v K (Isolated.pivot kern v M R pos X G B l p A t d q)
      (Summit.pivot kern v M R pos X G B l p A t d q) := by
  unfold Isolated.pivot Summit.pivot
  apply Found.prepend; intro μ
  apply Found.prepend; intro D
  apply Found.prepend; intro r
  apply Found.post (at_run _ _ _ _ _ _ _ _ _ _)
  intro z
  simp only [next_val,next_time,paid_val,paid_time,Pulse.bind_val,Pulse.bind_time,and_self]

private theorem constant {n : ℕ} (h : 4 ≤ n) : 8*n+3+29 ≤ 4*n^2 := by
  nlinarith

omit [DecidableEq K] in
theorem Found.disclose {v : Axis V} {q : Trace A} {p : Pulse A}
    (h : Found v K q p) (size : 4 ≤ v.len) :
    29 ≤ p.time-q.time ∧ ∃ (s : Site V K) (l r : List Piece),
      q.items = l ++ (s.segment v).items ++ r ∧
      (p.time-q.time) + (8*v.len+3) = 4*v.len^2 + 5*apart v (s.rowMap v) := by
  obtain ⟨_,s,l,r,i,t⟩ := h
  have := constant size
  exact ⟨by omega,s,l,r,i,by omega⟩


end
end FastLDMI.Audit.PrivateBatch
