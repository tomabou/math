import FastLDMI.Window.Queue.Group
import FastLDMI.DTree.Index

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}

theorem Wires.regular (w : Wires l l₀ l₁) (z : Room l H) :
    Batched.Regular l₀ H ∧ Batched.Regular l₁.reverse H := by
  obtain ⟨x,y⟩ := w.ordered z.order
  refine ⟨⟨x,?_,?_⟩,⟨y,?_,?_⟩⟩
  · intro y m
    obtain ⟨a,h,_,x,rfl⟩ := w.find.1 y m
    exact (z.legal _ h).2.2
  · intro i; have := w.count i; have := z.top i; omega
  · intro y m
    obtain ⟨a,h,_,x,rfl⟩ := w.find.2 y (List.mem_reverse.mp m)
    exact (z.legal _ h).2.2
  intro i; rw [Batched.count_reverse]; have := w.count i; have := z.top i; omega

structure Tray (V K : Type) where
  base : Matrix V V K
  tape : List (Slot V K)
  up : List (Line V K)
  down : List (Line V K)
  cell : V → List (Line V K)

namespace Tray

variable {x y : Tray V K}

def total (x : Tray V K) (i j : V) :=
  Batched.contribution x.up i j + Batched.contribution x.down i j

def apply (c : Bool) (x : Tray V K) : Matrix V V K :=
  Matrix.of fun i j => x.base i j + x.total i j - if c then x.total j i else 0

structure Valid (x : Tray V K) : Prop where
  wires : Wires x.tape x.up x.down
  length : ∀ j, (x.cell j).length = mass x.tape j
  value : ∀ i j, Batched.contribution (x.cell j) i j = x.total i j

def order (v : Axis V) := DTree.Index.ofAxis v

def empty (v : Axis V) (B : Matrix V V K) : Result (Tray V K) :=
  let r := (order v).fill ([] : List (Line V K)) fun _ => ⟨[],steps [.read]⟩
  ⟨⟨B,[],[],[],r.value⟩,r.cost + steps [.read,.read,.read,.read,.write,.write,.write,.write,.write]⟩

theorem empty_ok (v : Axis V) (B : Matrix V V K) (c : Bool) :
    let x := empty v B
    x.value.Valid ∧ x.value.tape = [] ∧ x.value.apply c = B ∧ x.cost ≤ 20*(v.len+1) := by
  obtain ⟨p,q⟩ := (order v).fill_spec (n:=1) ([] : List (Line V K))
    (fun _ => ⟨[],steps [.read]⟩) (fun _ => []) (fun _ => rfl) (fun _ => le_rfl)
  have u : (order v).len = v.len := rfl
  refine ⟨⟨.start,?_,?_⟩,rfl,?_,?_⟩
  · simp [empty,p,mass]
  · simp [empty,p,total,Batched.contribution]
  · ext; simp [apply,empty,total,Batched.contribution]
  simp only [empty,steps,List.length_cons,List.length_nil] at q ⊢
  rw [u] at q; omega

end Tray

end Queue

end
end FastLDMI.Gliding
