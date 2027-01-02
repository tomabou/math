import NR53.StackRunPrefix
import NR53.RestitchView

/-! Project a restitching step to a pivot, its laminar membership and scalar page addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

structure Nested (x : Refill.File F) : Prop where
  has : ∀ o < x.count, peak x o < x.width ∧ touches x o (peak x o) = true
  up : ∀ a b, a ≤ b → b < x.count → ∀ j < x.width, touches x a j = true →
    touches x b j = true → ∀ i < x.width, touches x a i = true → touches x b i = true

open Restart in
theorem nested_at {y : Copy F} {d : Table} {s : Mem ℕ} (g : Runs.Short.Sound y.1 d s) :
    Nested (refolded y d).1 := by
  let w := y.1.order
  have q : Runs.Valid w d := g.valid
  refine ⟨fun o h => (Runs.area_iff (x:=w) h).mp (Runs.has h q.sound),?_⟩
  intro a b l u j e r t i f z
  have A := (Runs.area_iff (x:=w) (l.trans_lt u)).mpr ⟨e,r⟩
  have B := (Runs.area_iff (x:=w) u).mpr ⟨e,t⟩
  exact ((Runs.area_iff (x:=w) u).mp ((q.sound.up l u A B)
    ((Runs.area_iff (x:=w) (l.trans_lt u)).mpr ⟨f,z⟩))).2

def point (x : Refill.File F) (o i : ℕ) :=
  if touches x o i then headAt x o i else x.root i

def center (x : Refill.File F) (o i : ℕ) :=
  if touches x o i then peak x o else i

def loc (x : Refill.File F) (o j : ℕ) := 1+o*(2*x.width)+2*j
abbrev act (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o j : ℕ) :=
  (event x p tip o).bind.slot j

theorem extent_eq (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o : ℕ) :
    (event x p tip o).bind.1.extent = x.width := rfl

theorem act_eq (p : ℕ) (tip : Mem ℕ) (o : ℕ) (e : i < x.width) :
    act x p tip o i = (run x p tip o).2.2.1 i (Fast.depth x i o) :=
  Restitch.slot (x:=x) rfl p tip o ⟨i,e⟩

theorem old_eq (p : ℕ) (tip : Mem ℕ) (o : ℕ) (e : i < x.width) :
    (event x p tip o).bind.1.old i = point x o i := by
  change tab 0 x.width (fun j => if touches x o j then ((run x p tip o).1 j).1 else x.root j) i = _
  rw [tab_in _ _ e,Restitch.cell (x:=x) rfl p tip o ⟨i,e⟩];rfl

theorem now_eq (p : ℕ) (tip : Mem ℕ) (o : ℕ) (e : i < x.width) :
    (event x p tip o).bind.1.now i = center x o i := tab_in 0 (center x o) e

theorem live_eq (p : ℕ) (tip : Mem ℕ) (o : ℕ) (e : i < x.width) :
    (event x p tip o).bind.1.live i = (act x p tip o i).head.1 := by
  let y := event x p tip o
  change tab false x.width (fun j => (y.slot j).head.1) i =
    (tab vacantSlot x.width y.slot i).head.1
  rw [tab_in _ _ e,tab_in _ _ e]

theorem addr_eq (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o : ℕ) :
    (run x p tip o).2.1 = 1+o*(2*x.width) := by
  induction o with
  | zero => rw [Nat.zero_mul];rfl
  | succ o ih =>
    change (run x p tip o).2.1 + 2*x.width = _
    rw [ih,Nat.succ_mul o,Nat.add_assoc]

theorem idx_eq (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o j : ℕ) :
    (event x p tip o).bind.idx j = loc x o j :=
  congrArg (· + 2*j) (addr_eq x p tip o)

end NR53.Branched.Restitch.Slim
