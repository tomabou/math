import NR53.RestitchData
import NR53.IndexHistory
import NR53.BadgeMatch

/-! Read only within the tabulated width. The physical top position is the actual number of previous insertions for that axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}

section

abbrev event (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o : ℕ) : Step F :=
  ((x,o),run x p tip o)

variable (l : x.width = n)

include l
theorem cell (p : ℕ) (tip : Mem ℕ) (o : ℕ) (i : Fin n) :
    (run x p tip o).1 i.val = x.cell i.val o := by
  induction o with
  | zero => exact tab_in _ _ (i.isLt.trans_eq l.symm)
  | succ o ih =>
    change tab (blank F) x.width (fun a => x.write a o ((run x p tip o).1 a)) i.val =
      x.write i.val o (x.cell i.val o)
    rw [tab_in _ _ (i.isLt.trans_eq l.symm),ih]

theorem depth (p : ℕ) (tip : Mem ℕ) (o : ℕ) (i : Fin n) :
    (event x p tip o).depth i.val = (x.pile n o i).2.1 :=
  congrArg (fun a : Refill.Cell F => a.2.2.2.1) (cell l p tip o i)

theorem value (p : ℕ) (tip : Mem ℕ) (o : ℕ) (i : Fin n) :
    (event x p tip o).value i.val = x.price n o i :=
  congrArg (fun a : Refill.Cell F => a.2.1) (cell l p tip o i)

theorem slot (p : ℕ) (tip : Mem ℕ) (o : ℕ) (i : Fin n) :
    (event x p tip o).bind.slot i.val = (run x p tip o).2.2.1 i.val (x.pile n o i).2.1 := by
  let z := event x p tip o
  have e : i.val < z.len := i.isLt.trans_eq l.symm
  change tab vacantSlot z.len z.slot i.val = _
  rw [tab_in _ _ e,Step.slot]
  exact congrArg ((run x p tip o).2.2.1 i.val) (depth l p tip o i)

theorem written (p : ℕ) (tip : Mem ℕ) (o : ℕ) (i : Fin n) :
    (run x p tip (o+1)).2.2.1 i.val = store ((run x p tip o).2.2.1 i.val)
      ((x.pile n o i).2.1+1) ((event x p tip o).bind.slots i.val) := by
  rw [← depth l p tip o i]
  exact tab_in (fun _ => vacantSlot) (fun k =>
    store ((run x p tip o).2.2.1 k) ((event x p tip o).depth k+1) ((event x p tip o).bind.slots k))
    (i.isLt.trans_eq l.symm)

end

/-! Every occupied slot at a previous time is preserved. This argument also covers an arbitrary interval belonging to a disjoint subtree. -/
section
open Wedge.Recover
variable {M : Finset (Fin n)} {s π ρ : Fin n → ℤ} {X : Set (Fin n)}
  {A : Tagged F (Fin n) (Fin p)} {a : Fin n → Fin p → Prop} {h : ℕ}
  (l : x.width = n)

theorem positive (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o : ℕ) :
    0 < (run x p tip o).2.1 := by
  induction o with
  | zero => exact Nat.zero_lt_one
  | succ o ih => exact (event x p tip o).bind.pos ih

theorem monotone (x : Refill.File F) (o : ℕ) (i : Fin n) :
    (x.pile n o i).2.1 ≤ (x.pile n (o+1) i).2.1 := by
  change (x.cell i.val o).2.2.2.1 ≤ (x.write i.val o (x.cell i.val o)).2.2.2.1
  simp only [File.write]
  split
  · exact Nat.le_succ _
  exact le_rfl

theorem deeper (b : o ≤ m) (i : Fin n) : (x.pile n o i).2.1 ≤ (x.pile n m i).2.1 := by
  induction b with
  | refl => exact le_rfl
  | step b ih => exact ih.trans (monotone _ _ _)

include l
theorem remain (b : o ≤ m) (u : h ≤ (x.pile n o i).2.1)
    (c : IndexStack.memory (run x p tip o).2 M s π i h X A) :
    IndexStack.memory (run x p tip m).2 M s π i h X A := by
  induction b with
  | refl => exact c
  | @step m b ih =>
    obtain ⟨Y,y,t,r⟩ := ih
    refine ⟨Y,y,t,fun q v => ?_⟩
    rw [written l,store_other _ _ (Nat.ne_of_lt (Nat.lt_succ_of_le (u.trans (deeper b i))))]
    exact (r q v).keep (event x p tip m).bind.keep (event x p tip m).bind.protect

theorem keep (b : o ≤ m)
    (c : Badge a (IndexStack.memory (run x p tip o).2 M s) s π (x.pile n o) j X A) :
    Badge a (IndexStack.memory (run x p tip m).2 M s) s π (x.pile n o) j X A :=
  c.weaken (fun _ _ _ g _ _ _ => remain l b g)

theorem move (b : o ≤ m) (odd : ∀ i, s i % 2 = 1)
    (c : Badge a (IndexStack.memory (run x p tip o).2 M s) s π (x.pile n o) j X A)
    (e : ∀ i ∈ X, ρ i = π i) (g : ∀ i ∈ X, x.cell i.val m = x.cell i.val o) :
    Badge a (IndexStack.memory (run x p tip m).2 M s) s ρ (x.pile n m) j X A := by
  apply (keep l b c).move IndexStack.flexible odd e
  intro i t
  unfold File.pile
  rw [g i t]
  exact Pile.Same.refl _

end

end NR53.Branched.Restitch
