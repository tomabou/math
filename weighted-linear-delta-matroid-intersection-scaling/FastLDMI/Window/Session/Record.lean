import FastLDMI.Window.Session.Fare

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

abbrev Tape (V K : Type) := List (List (Slot V K))

structure Valid (n b : ℕ) (z : Tape V K) : Prop where
  ready : ∀ l ∈ z, Queue.Room l (2*b)
  short : ∀ l ∈ z, l.length ≤ 10*(n+1)

theorem Valid.cons (q : Valid n b z) (a : Queue.Room l (2*b))
    (u : l.length ≤ 10*(n+1)) : Valid n b (l::z) := by
  constructor
  · intro t p; rcases List.mem_cons.mp p with rfl|v; exact a; exact q.ready _ v
  intro t p; rcases List.mem_cons.mp p with rfl|v; exact u; exact q.short _ v

theorem Valid.legal (q : Valid n b z) : Queue.Legal z.flatten := by
  intro a w
  obtain ⟨l,r,j⟩ := List.mem_flatten.mp w
  exact (q.ready _ r).legal _ j

structure Live (V K : Type) where
  tray : Queue.Tray V K
  log : Tape V K
  elapsed : ℕ

namespace Live

variable {s o : Live V K}

def paid (s : Live V K) := s.tray.tape::s.log
def events (s : Live V K) := s.tray.tape ++ s.log.flatten
def turns (s : Live V K) (b : ℕ) := s.log.length*b+s.elapsed
def debt (s : Live V K) (n b r : ℕ) := fare n b r 0 s.tray.tape.length
def table (s : Live V K) (mode : Bool) := s.tray.apply mode

structure Good (n b : ℕ) (s : Live V K) : Prop where
  query : s.tray.Valid
  logs : Valid n b s.log
  order : Queue.Room s.tray.tape (2*s.elapsed)
  short : s.tray.tape.length ≤ 10*(n+1)
  ticks : s.elapsed < b

theorem Good.budget (q : Good n b s) : Queue.Room s.tray.tape (2*b) :=
  q.order.mono (by have := q.ticks; omega)

theorem Good.closing (q : Good n b s) : Valid n b s.paid := q.logs.cons q.budget q.short

theorem Good.legal (q : Good n b s) : Queue.Legal s.events := q.closing.legal

def start (v : Axis V) (X : Matrix V V K) : Result (Live V K) :=
  let y := Tray.empty v X
  ⟨⟨y.value,[],0⟩,y.cost + steps [.read,.read,.read,.read,.write,.write,.write,.write]⟩

theorem start_ok (mode : Bool) (v : Axis V) (h : 0 < b) (X : Matrix V V K) (A : ℕ) :
    let y := start v X
    Good v.len b y.value ∧ y.value.events = [] ∧ y.value.table mode = X ∧
    y.value.turns b = 0 ∧ y.value.debt v.len b (A+600) = 0 ∧
    y.cost ≤ fare v.len b (A+600) 1 0 := by
  obtain ⟨e,t,p,q⟩ := Tray.empty_ok v X mode
  refine ⟨⟨e,⟨by simp [start],by simp [start]⟩,?_,?_,h⟩,
    by simp [start,t,events],p,by simp [start,turns],by simp [start,debt,t,fare_zero],?_⟩
  · simp only [start,t]
    exact ⟨⟨by simp,by simp⟩,fun _ => Nat.zero_le _⟩
  · simp [start,t]
  exact le_trans (Nat.add_le_add_right q _) (open_bound _ _ _)

end Live

end Session

end
end FastLDMI.Gliding
