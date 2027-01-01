import FastLDMI.Pulse.Rule
import FastLDMI.Window.Session.Balance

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

def replay (v : Axis V) (d : MM.Bank) (h : 0 < b) (X : Matrix V V K) :
    Tape V K → Result (Matrix V V K)
  | [] => ⟨X,steps [.read,.jump,.write]⟩
  | l::m =>
    let y := replay v d h X m
    let x := Queue.execute v d h false l y.value
    ⟨x.value,y.cost+x.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.read,
      .read,.read,.read,.write]⟩

theorem replay_ok (g : Batched.Batch d ε C N v.len b) (p : Valid v.len b z) (X : Matrix V V K) :
    (replay v d g.pos X z).value = Queue.apply false z.flatten X ∧
    (replay v d g.pos X z).cost ≤ 3 + fare v.len b (rate C ε N) z.length z.flatten.length := by
  induction z with
  | nil => exact ⟨rfl,Nat.le_add_right _ _⟩
  | cons l m ih =>
    have q : Valid v.len b m :=
      ⟨fun a t => p.ready _ (List.mem_cons_of_mem _ t),fun a t => p.short _ (List.mem_cons_of_mem _ t)⟩
    obtain ⟨a,r⟩ := ih q
    obtain ⟨e,u⟩ := Queue.execute_ok g (p.ready l List.mem_cons_self) (p.short l List.mem_cons_self)
      false (replay v d g.pos X m).value
    rw [a] at e u
    simp only [replay,e,a,List.flatten_cons,List.length_cons,List.length_append,Queue.apply_append]
    rw [add_comm l.length, fare_add]
    have j := last v.len b (Queue.cost C ε N) l.length
    simp only [steps,List.length_cons,List.length_nil]
    unfold rate
    unfold rate at r
    exact ⟨trivial,by omega⟩

def action (v : Axis V) (d : MM.Bank) (h : 0 < b) (z : Tape V K)
    (X : Matrix V V K) := Pulse.invoke (replay v d h X z)

theorem action_ok [Fintype V] (g : Batched.Batch d ε C N v.len b) (p : Valid v.len b z)
    (X : Matrix V V K) :
    (action v d g.pos z X).Ensures (· = X * (Queue.forward z.flatten)⁻¹)
      (4+fare v.len b (rate C ε N) z.length z.flatten.length) := by
  obtain ⟨i,c⟩ := replay_ok g p X
  rw [Queue.action p.legal] at i
  exact ⟨i,show 1+_ ≤ _ by omega⟩

end Session

end
end FastLDMI.Gliding
