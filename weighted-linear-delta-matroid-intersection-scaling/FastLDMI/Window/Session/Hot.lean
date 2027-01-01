import FastLDMI.Window.Session.Deposit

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

/-! # Online registration between consecutive time boundaries -/

structure Hot (n b : ℕ) (s : Live V K) : Prop where
  query : s.tray.Valid
  logs : Valid n b s.log
  order : Queue.Room s.tray.tape (2*(s.elapsed+1))
  short : s.tray.tape.length ≤ 10*(n+1)
  ticks : s.elapsed < b

theorem Live.Good.hot (x : Live.Good n b s) : Hot n b s :=
  ⟨x.query,x.logs,x.order.mono (by omega),x.short,x.ticks⟩

theorem Hot.budget (x : Hot n b s) : Queue.Room s.tray.tape (2*b) :=
  x.order.mono (by have := x.ticks; omega)

theorem Hot.put (q : Hot n b s) (X : Matrix V V K) :
    Hot n b (Add.put s X) :=
  ⟨⟨q.query.wires,q.query.length,q.query.value⟩,q.logs,q.order,q.short,q.ticks⟩

structure Accept (n : ℕ) (s : Live V K) (a : Slot V K) : Prop where
  legal : a.legal
  order : ∀ p ∈ s.tray.tape, Queue.compatible a p
  room : ∀ i ∈ a.zone, Queue.mass s.tray.tape i < 2*(s.elapsed+1)
  short : s.tray.tape.length < 10*(n+1)

def emit (v : Axis V) (c : Bool) (s : Live V K) (a : Slot V K) : Result (Live V K) :=
  let y := Queue.Tray.insert v c s.tray a
  ⟨⟨y.value,s.log,s.elapsed⟩,y.cost+steps [.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.write,.write,.write]⟩

structure Raised (s o : Live V K) (a : Slot V K) (c : Bool) (n b : ℕ) : Prop where
  hot : Hot n b o
  tray : o.tray.tape = a::s.tray.tape
  log : o.log = s.log
  elapsed : o.elapsed = s.elapsed
  table : o.table c = a.effect c (s.table c)

namespace Raised
variable (q : Raised s o a c n b)
include q

theorem tape : o.events = a::s.events := by simp [Live.events,q.tray,q.log]
theorem turns : o.turns b = s.turns b := by simp [Live.turns,q.elapsed,q.log]

end Raised

theorem emit_ok (x : Hot v.len b s) (p : Accept v.len s a) (c : Bool) :
    let y := emit v c s a
    Raised s y.value a c v.len b ∧
      y.cost ≤ 100*(v.len+1)*(2*b+1)+12 := by
  obtain ⟨e,t,f,k⟩ := x.query.insert_ok x.budget p.legal v c
  refine ⟨⟨⟨e,x.logs,?_,?_,x.ticks⟩,t,rfl,rfl,f⟩,Nat.add_le_add_right k _⟩
  · dsimp only [emit]
    rw [t]
    refine ⟨⟨?_,List.pairwise_cons.mpr ⟨p.order,x.order.order⟩⟩,?_⟩
    · intro y m; rcases List.mem_cons.mp m with rfl|u
      · exact p.legal
      exact x.order.legal _ u
    intro i; rw [Queue.mass_cons]
    split
    · exact p.room i (by assumption)
    rw [add_zero]; exact x.order.top i
  dsimp only [emit]; rw [t,List.length_cons];exact p.short

end Session

end
end FastLDMI.Gliding
