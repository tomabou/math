import FastLDMI.Window.Session.Replay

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

abbrev Capsule (V K : Type) := Matrix V V K → Pulse (Matrix V V K)

def discharge (mode : Bool) (v : Axis V) (d : MM.Bank) (h : 0 < b) (s : Live V K) :
    Result (Matrix V V K × Capsule V K) :=
  let y := Queue.Tray.finish v d h mode s.tray
  ⟨(y.value,action v d h (s.tray.tape::s.log)),y.cost+steps [.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,.write,.write,.write,.write,.write]⟩

theorem discharge_ok (mode : Bool) [Fintype V] (g : Batched.Batch d ε C N v.len b)
    (q : Live.Good v.len b s) (u : s.turns b ≤ b*b) (e : s.events.length ≤ 10*(v.len+1)) :
    let x := discharge mode v d g.pos s
    let r := rate C ε N
    x.value.1 = s.table mode ∧ x.cost ≤ s.debt v.len b r + fare v.len b r 1 0 ∧
    ∀ X, (x.value.2 X).Ensures (· = X*(Queue.forward s.events)⁻¹)
      (4+32*r*(v.len+1)^2*b) := by
  obtain ⟨z,t⟩ := q.query.finish_ok g q.budget le_rfl q.short mode
  refine ⟨z,?_,fun X => (action_ok g q.closing X).mono
    (Nat.add_le_add_left (paid_bound q u g.width e _) _)⟩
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
