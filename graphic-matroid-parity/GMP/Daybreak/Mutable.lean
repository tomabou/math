import GMP.Epoch.Memory
import GMP.Hues.Private

/-!
# Initial row colors, private lists and opening stamps

Each pass returns the original array. Both pools of credits are
included in the initialization cost.
-/

namespace GMP.Daybreak

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

open GMP.Direct

abbrev Meta := Array Shell.Meta

def lists (a : Meta) : Run (Meta × Hues.Private.Desk) :=
  Cost.bind (Hues.start a) fun v =>
    let y := frame Hues.Private.prepare (v.2,v.1)
    ((y.1.2.1,y.1.2.2,y.1.1),y.2)

def enroll (a : Meta) : Run (Meta × Epoch.Mutable) :=
  Cost.bind (Stamp.start a) fun v =>
    let y := frame lists (v.2,v.1)
    ((y.1.2.1,y.1.2.2,y.1.1),y.2)

theorem lists_checked : Checked Bit lists := by
  unfold lists
  certify_cost [Hues.start_checked,Hues.Private.prepare_checked]

theorem enroll_checked : Checked Bit enroll := by
  unfold enroll
  certify_cost [Stamp.checked,lists_checked]

variable {n m k c cap : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

def Ready (h : FrozenChart G s t k a) (v : Epoch.Mutable) :=
  Direct.Listed h (h.atStart true) v.1 ∧
  Stamp.Fits (h.atStart true) v.2 ∧ Stamp.Same (h.atStart true).keep v.2

noncomputable def registry := 47*Stamp.rate + 62000 + Hues.Private.price + 2

attribute [local irreducible] Hues.start Hues.Private.prepare Stamp.start Hues.Private.bank

private theorem registry_cost {w p q r x y A B : ℕ} (pos : 0 < w)
    (stamp : p ≤ 47*(A*w))
    (colors : q+y ≤ 62000*w)
    (classes : r+x ≤ B*w) :
    p+(q+r+1)+1+(x+y) ≤ (47*A + 62000 + B + 2)*w := by
  simp only [Nat.add_mul,Nat.mul_assoc 47]
  omega

theorem enroll_spec (sh : Budget.Shape n m k) (h : FrozenChart G s t k a) :
    let y := enroll h.pack.1.1
    y.1.1 = h.pack.1.1 ∧ Ready h y.1.2 ∧
      y.2 + Direct.bank (h.atStart true) y.1.2.1 ≤ registry * (m*Time.width n) := by
  have compact : Schedule.Compact n m := ⟨sh.vertices,sh.pairs,sh.dense,sh.simple⟩
  obtain ⟨same₁,active,marks,p⟩ := Stamp.setup h
  obtain ⟨same₂,valid,q⟩ := Hues.start_le compact h
  obtain ⟨same₃,ok,r⟩ := Hues.Private.prepare_spec compact h (h.atStart true)
  simp only [enroll,lists,Cost.bind,frame,same₁,same₂,same₃]
  refine ⟨trivial,⟨⟨ok,valid⟩,active,marks⟩,?_⟩
  have stamp := p.trans (Nat.mul_le_mul_left Stamp.rate (Hues.rows compact))
  rw [Nat.mul_left_comm Stamp.rate] at stamp
  have pos := Nat.mul_pos sh.pairs (Time.width_pos sh.vertices)
  exact registry_cost (A := Stamp.rate) (B := Hues.Private.price) pos stamp q r

end GMP.Daybreak
