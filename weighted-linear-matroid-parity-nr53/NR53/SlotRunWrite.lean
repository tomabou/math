import NR53.SlotRunAxes

/-! Only membership advances the slot read by the active ledger. No update of a dormant axis is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

def birthSlot (tags tip : Mem ℕ) (i : ℕ) :=
  let k := tags i - 1
  Slot.single (false,k,tip k)

theorem act_zero (p : ℕ) (tip : Mem ℕ) (e : i < x.width) :
    act x p tip 0 i = birthSlot (baseTags p x.root tip) tip i := by
  rw [act_eq p tip _ e]
  let a := birthSlot (baseTags p x.root tip) tip
  change tab (fun _ => vacantSlot) x.width (fun k _ => tab vacantSlot x.width a k) i 0 = _
  rw [tab_in _ _ e,tab_in _ _ e]

theorem act_step (p : ℕ) (tip : Mem ℕ) (o : ℕ) (e : i < x.width) :
    act x p tip (o+1) i =
      if touches x o i then (event x p tip o).bind.change (event x p tip o).bind.tables i
      else act x p tip o i := by
  rw [act_eq _ _ _ e,act_eq _ _ _ e]
  have w : (run x p tip (o+1)).2.2.1 i =
      store ((run x p tip o).2.2.1 i) (Fast.depth x i o+1) ((event x p tip o).bind.slots i) :=
    Restitch.written (x:=x) rfl p tip o ⟨i,e⟩
  rw [w]
  by_cases q : touches x o i = true
  · rw [ite_eq_left q,depth_add q,store_same,Bind.slots,tab_in _ _ (show i <
      (event x p tip o).bind.1.extent from e)]
  rw [ite_eq_right q,depth_skip q,store_other _ _ (Ne.symm (Nat.succ_ne_self _))]

theorem act_same (p : ℕ) (tip : Mem ℕ) (e : i < x.width) (l : a ≤ b)
    (w : Fast.depth x i b = Fast.depth x i a) :
    act x p tip b i = act x p tip a i := by
  induction b,l using Nat.le_induction with
  | base => rfl
  | succ b h ih =>
    have r := depth_mono x i h
    by_cases y : touches x b i = true
    · rw [depth_add y] at w;omega
    rw [act_step p tip _ e,ite_eq_right y,ih ((depth_skip y).symm.trans w)]

theorem head_start (z : Fast.depth x i o = 0) : headAt x o i = x.root i :=
  head_same (Nat.zero_le o) z

theorem act_start (p : ℕ) (tip : Mem ℕ) (e : i < x.width) (z : Fast.depth x i o = 0) :
    act x p tip o i = birthSlot (baseTags p x.root tip) tip i :=
  (act_same p tip e (Nat.zero_le o) z).trans (act_zero p tip e)

theorem epoch (p : ℕ) (tip : Mem ℕ) (e : i < x.width) (a : touches x o i = true) :
    act x p tip (o+1) i = (event x p tip o).bind.change (event x p tip o).bind.tables i := by
  rw [act_step p tip _ e,ite_eq_left a]

end NR53.Branched.Restitch.Slim
