import FastLDMI.Window.Epoch.Post

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Session
open Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}
variable {t m₀ k₀ : ℕ} {z : List (List (Slot V K))}
variable {x y : Tray V K}
variable {s o : Live V K}

theorem long_elapsed (g : Live.Good n b s) (u : s.turns b ≤ 260*(n+1)) (x : n+1 ≤ b*b) :
    s.log.length ≤ 260*b := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b from lt_of_le_of_lt (Nat.zero_le _) g.ticks)
  exact (Nat.le_add_right _ _).trans (u.trans ((Nat.mul_le_mul_left 260 x).trans_eq (by ring)))

theorem long_block_price (n b r : ℕ) (h : 0 < b) (k t : ℕ)
    (w : b*b ≤ 10*(n+1)) (t₀ : t ≤ 260*b+1) (u : k ≤ 280*(n+1)) :
    fare n b r t k ≤ 541*r*(n+1)^2*b := by
  unfold fare
  have a : t*(n+1)+k*b ≤ 541*(n+1)*b := by
    apply le_trans (b:=(261*b)*(n+1)+280*(n+1)*b)
    · gcongr; omega
    exact le_of_eq (by ring)
  exact (Nat.mul_le_mul_left (r*(n+1)) a).trans_eq (by ring)

theorem long_total_bound (g : Live.Good n b s) (u : s.turns b ≤ 260*(n+1)) (x : n+1 ≤ b*b)
    (w : b*b ≤ 10*(n+1)) (e : s.events.length ≤ 10*(n+1)) (r : ℕ) :
    total s n b r ≤ 541*r*(n+1)^2*b :=
  long_block_price _ _ _ (lt_of_le_of_lt (Nat.zero_le _) g.ticks) _ _ w
    (Nat.le_succ_of_le (long_elapsed g u x)) (by omega)

theorem long_paid_bound (g : Live.Good n b s) (u : s.turns b ≤ 260*(n+1)) (x : n+1 ≤ b*b)
    (w : b*b ≤ 10*(n+1)) (e : s.events.length ≤ 10*(n+1)) (r : ℕ) :
    fare n b r s.paid.length s.paid.flatten.length ≤ 541*r*(n+1)^2*b :=
  long_block_price _ _ _ (lt_of_le_of_lt (Nat.zero_le _) g.ticks) _ _ w
    (Nat.succ_le_succ (long_elapsed g u x)) (show s.events.length ≤ _ by omega)

theorem long_discharge_ok (mode : Bool) [Fintype V] (g : Batched.Batch d ε C N v.len b)
    (q : Live.Good v.len b s) (u : s.turns b ≤ 260*(v.len+1)) (x : v.len+1 ≤ b*b) (e : s.events.length ≤ 10*(v.len+1)) :
    let x := discharge mode v d g.pos s
    let r := rate C ε N
    x.value.1 = s.table mode ∧ x.cost ≤ s.debt v.len b r + fare v.len b r 1 0 ∧
    ∀ X, (x.value.2 X).Ensures (· = X*(Queue.forward s.events)⁻¹)
      (4+541*r*(v.len+1)^2*b) := by
  obtain ⟨z,t⟩ := q.query.finish_ok g q.budget le_rfl q.short mode
  refine ⟨z,?_,fun X => (action_ok g q.closing X).mono
    (Nat.add_le_add_left (long_paid_bound q u x g.width e _) _)⟩
  let k := s.tray.tape.length
  have i : Queue.Tray.pay C ε N ≤ Queue.cost C ε N := Nat.le_add_right ..
  have w := t.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (v.len+1) i))
  have y := last v.len b (Queue.cost C ε N) k
  have w' := Nat.add_le_add_right w 20
  have e' : fare v.len b (rate C ε N) 1 k =
      s.debt v.len b (rate C ε N) + fare v.len b (rate C ε N) 1 0 := by
    rw [Live.debt,← fare_add];simp [k]
  exact w'.trans (y.trans_eq e')

end Session

end
end FastLDMI.Gliding
