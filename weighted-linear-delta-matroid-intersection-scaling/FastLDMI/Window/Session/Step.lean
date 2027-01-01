import FastLDMI.Window.Session.Record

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

structure Allowed (n : ℕ) (s : Live V K) (l : List (Slot V K)) : Prop where
  sound : Queue.Sound (l++s.tray.tape)
  bound : ∀ i, Queue.mass l i ≤ 2
  short : (l++s.tray.tape).length ≤ 10*(n+1)

theorem Allowed.derive (u : Queue.Room l 2) (t : Live.Good n b s)
    (h : ∀ a ∈ l, ∀ p ∈ s.tray.tape, Queue.compatible a p)
    (w : (l++s.tray.tape).length ≤ 10*(n+1)) :
    Allowed n s l := ⟨(u.append t.order h).toSound,u.top,w⟩

theorem Allowed.proved (v : Allowed n s l) (u : Live.Good n b s) :
    Queue.Room (l++s.tray.tape) (2*(s.elapsed+1)) := by
  refine ⟨v.sound,fun i => ?_⟩
  rw [Queue.mass_append]
  have := v.bound i; have := u.order.top i; omega

theorem Allowed.covered (v : Allowed n s l) (u : Live.Good n b s) :
    Queue.Room (l++s.tray.tape) (2*b) :=
  (v.proved u).mono (by have := u.ticks; omega)

structure Change (mode : Bool) (s : Live V K) (l : List (Slot V K)) (n b r : ℕ)
    (y : Result (Live V K)) : Prop where
  good : Live.Good n b y.value
  events : y.value.events = l++s.events
  table : y.value.table mode = Queue.apply mode l (s.table mode)
  turns : y.value.turns b = s.turns b + 1
  sum : ∃ d, y.value.log.length = s.log.length + d ∧
    y.cost+y.value.debt n b r ≤ s.debt n b r + fare n b r d (2*l.length+1)

def append (mode : Bool) (v : Axis V) (d : MM.Bank) (h : 0 < b) (s : Live V K) (l : List (Slot V K)) :
    Result (Live V K) :=
  let y := Queue.push v mode s.tray l
  if s.elapsed+1 < b then
    ⟨⟨y.value,s.log,s.elapsed+1⟩,y.cost+steps [.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.add,.read,.jump,.read,.read,.read,.read,.write,.write,.write,.write]⟩
  else
    let z := Queue.Tray.finish v d h mode y.value
    let q := Queue.Tray.empty v z.value
    ⟨⟨q.value,y.value.tape::s.log,0⟩,y.cost+z.cost+q.cost+steps [.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.add,.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩

end Session

end
end FastLDMI.Gliding
