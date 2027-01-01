import FastLDMI.Window.Queue.Entry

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

def attach (x : Tray V K) (a : Slot V K) (u : V → K) : Tray V K where
  base := x.base
  tape := a :: x.tape
  up := if a.rise then link a u :: x.up else x.up
  down := if a.rise then x.down else link a u :: x.down
  cell := fun j => if j ∈ a.zone then link a u :: x.cell j else x.cell j

theorem attach_total (x : Tray V K) (a : Slot V K) (u : V → K) (i j : V) :
    (x.attach a u).total i j = x.total i j + u i * a.row j := by
  cases h : a.rise <;> simp [attach,total,h,link,Batched.contribution] <;> ring

theorem Valid.attach (z : x.Valid) (p : a.legal) (u : V → K) :
    (x.attach a u).Valid := by
  refine ⟨z.wires.add a u,?_,?_⟩
  · intro j; by_cases s : j ∈ a.zone <;> simp [Tray.attach,mass_cons,s,z.length]
  intro i j
  rw [attach_total,← z.value]
  by_cases h : j ∈ a.zone
  · simp [Tray.attach,h,Batched.contribution,link,add_comm]
  have e : a.row j = 0 := by by_contra q; exact h (p.2.2 _ q)
  simp [Tray.attach,h,e]

def bump (v : Axis V) (x : Tray V K) (a : Slot V K) (u : V → K) :=
  (order v).fill ([] : List (Line V K)) fun j =>
    ⟨if j ∈ a.zone then link a u :: x.cell j else x.cell j,
      steps [.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
        .write,.write,.write,.write,.write,.write]⟩

theorem bump_ok (v : Axis V) (x : Tray V K) (a : Slot V K) (u : V → K) :
    (bump v x a u).value = (x.attach a u).cell ∧ (bump v x a u).cost ≤ 8 + 23*v.len := by
  apply DTree.Index.fill_spec (n:=16)
  · intro i; rfl
  intro i; exact le_rfl

def write (v : Axis V) (x : Tray V K) (a : Slot V K) (u : V → K) :
    Result (Tray V K) :=
  let q := bump v x a u
  let y := link a u
  let r := if a.rise then y::x.up else x.up
  let s := if a.rise then x.down else y::x.down
  ⟨⟨x.base,a::x.tape,r,s,q.value⟩,q.cost+
    steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.write,.write,.write,
      .read,.read,.jump,.read,.read,.write,.write,.read,.read,.write,.write,.read,.read,
      .write,.write,.write,.write,.write,.write,.write]⟩

theorem write_ok (v : Axis V) (x : Tray V K) (a : Slot V K) (u : V → K) :
    (write v x a u).value = x.attach a u ∧ (write v x a u).cost ≤ 40 + 23*v.len := by
  obtain ⟨p,q⟩ := bump_ok v x a u
  simp only [write,p,steps,List.length_cons,List.length_nil]
  exact ⟨rfl,by omega⟩

end Tray

end Queue

end
end FastLDMI.Gliding
