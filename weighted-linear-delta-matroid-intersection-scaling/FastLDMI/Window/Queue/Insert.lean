import FastLDMI.Window.Queue.Attach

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
namespace Tray
variable {x y : Tray V K}

end Tray

def Slot.effect (a : Slot V K) (c : Bool) (A : Matrix V V K) : Matrix V V K :=
  Matrix.of fun i j => A i j - A i a.hub * a.row j +
    if c then A j a.hub * a.row i else 0

namespace Tray
variable {x : Tray V K}

theorem attach_eq (x : Tray V K) (a : Slot V K) (c : Bool) :
    (x.attach a (fun i => -x.apply c i a.hub)).apply c =
      a.effect c (x.apply c) := by
  ext i j
  simp only [apply,of_apply,attach_total,Slot.effect]
  change x.base i j + _ - _ = _
  cases c <;> simp <;> ring

def insert (v : Axis V) (c : Bool) (x : Tray V K) (a : Slot V K) : Result (Tray V K) :=
  let r := column v c x a.hub
  let y := write v x a r.value
  ⟨y.value,r.cost+y.cost+steps [.read,.read,.read,.read,.read,.read,.read,.write]⟩

theorem Valid.insert_ok (z : x.Valid) (w : Room x.tape H) (p : a.legal)
    (v : Axis V) (c : Bool) :
    let y := insert v c x a
    y.value.Valid ∧ y.value.tape = a::x.tape ∧
    y.value.apply c = a.effect c (x.apply c) ∧ y.cost ≤ 100*(v.len+1)*(H+1) := by
  obtain ⟨r,u⟩ := z.column_ok w c v a.hub
  obtain ⟨q,t⟩ := write_ok v x a (fun i => -x.apply c i a.hub)
  simp only [insert,r,q,steps,List.length_cons,List.length_nil]
  refine ⟨z.attach p _,rfl,attach_eq _ _ _,?_⟩
  nlinarith

end Tray

end Queue

end
end FastLDMI.Gliding
