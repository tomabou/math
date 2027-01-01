import FastLDMI.Window.Session.Append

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

def total (s : Live V K) (n b r : ℕ) :=
  fare n b r s.log.length (2*s.events.length+s.turns b)

theorem Change.payment {r : ℕ} {q : Result (Live V K)}
    (p : Change c s l n b r q) :
    q.cost+q.value.debt n b r + total s n b r ≤
      s.debt n b r + total q.value n b r := by
  obtain ⟨u,e,f⟩ := p.sum
  unfold total
  rw [e,p.events,List.length_append,p.turns,
    show 2*(l.length+s.events.length)+(s.turns b+1) =
      2*s.events.length+s.turns b + (2*l.length+1) by omega,
    fare_add]
  omega

theorem elapsed (g : Live.Good n b s) (u : s.turns b ≤ b*b) :
    s.log.length ≤ b := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b from lt_of_le_of_lt (Nat.zero_le _) g.ticks)
  exact (Nat.le_add_right _ _).trans u

theorem block_price (n b r : ℕ) (h : 0 < b) (k t : ℕ)
    (w : b*b ≤ 10*(n+1)) (t₀ : t ≤ b+1) (u : k ≤ 30*(n+1)) :
    fare n b r t k ≤ 32*r*(n+1)^2*b := by
  unfold fare
  have a : t*(n+1)+k*b ≤ 32*(n+1)*b := by
    apply le_trans (b:=(2*b)*(n+1)+30*(n+1)*b)
    · gcongr; omega
    exact le_of_eq (by ring)
  exact (Nat.mul_le_mul_left (r*(n+1)) a).trans_eq (by ring)

theorem total_bound (g : Live.Good n b s) (u : s.turns b ≤ b*b)
    (w : b*b ≤ 10*(n+1)) (e : s.events.length ≤ 10*(n+1)) (r : ℕ) :
    total s n b r ≤ 32*r*(n+1)^2*b :=
  block_price _ _ _ (lt_of_le_of_lt (Nat.zero_le _) g.ticks) _ _ w
    (Nat.le_succ_of_le (elapsed g u)) (by omega)

theorem paid_bound (g : Live.Good n b s) (u : s.turns b ≤ b*b)
    (w : b*b ≤ 10*(n+1)) (e : s.events.length ≤ 10*(n+1)) (r : ℕ) :
    fare n b r s.paid.length s.paid.flatten.length ≤ 32*r*(n+1)^2*b :=
  block_price _ _ _ (lt_of_le_of_lt (Nat.zero_le _) g.ticks) _ _ w
    (Nat.succ_le_succ (elapsed g u)) (show s.events.length ≤ _ by omega)

end Session

end
end FastLDMI.Gliding
