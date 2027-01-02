import NR15.Flag.PaleBatch

/-! Runtime of all pale-pair measurements. The old packet is
enumerated once, then only the selected ranks are read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Batch
open NR53 NR15.Run Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck Bundle Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j n m a k : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d D : Ledger F N L}


def tally (x : Input F) :=
  Counter.width (handle x) + width x + pairs x * widthOf x

variable {b : ι → Input F} {s : ι → Summary F}
    (u : Budget T) (h : ∀ i, (tally (b i):ℝ) ≤ T i)
    (w : ∀ i, (width (s i).1:ℝ) ≤ T i)

theorem pos (x : Input F) : 1 ≤ widthOf x := by
  unfold widthOf
  rw [(Counter.names _).2]
  exact card_pos.mpr ⟨_,Counter.zero⟩

include u h in
theorem paid_list : Paid F b (list ∘ b) T := by
  let W := fun i => (widthOf (b i):ℝ)
  let r := fun i => pairs (b i)
  have v : Budget W := fun i => by unfold W; exact_mod_cast pos _
  have c : ∀ i, (Counter.width (handle (b i)):ℝ) ≤ T i := fun i =>
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans (h i)
  have f := (show Fixed F (@handle F) by circuit)
  have y := (f.paid b u).seq (Counter.paid_ready u c)
  let z := fun i => (b i,Counter.ready (handle (b i)))
  have m : ∀ i, (r i:ℝ) * W i ≤ 1 * T i := by
    intro i
    rw [one_mul]
    refine le_trans ?_ (h i)
    unfold r W
    exact_mod_cast (Nat.le_add_left _ _)
  apply (Paid.input.pair y).seq
  refine Paid.tabulate (n:=r) (f:=fun i j =>
    Counter.emit ((z i).2,(row (b i) j).1)) u v 1 (by simpa using m)
    ((show Fixed F (fun a : Input F × Counter.Window => pairs a.1) by circuit).paid z u)
    ((show Fixed F (fun _ : Input F × Counter.Window => ((empty,empty):Emitted F × Emitted F))
      by unfold empty; circuit).paid z u) ?_
  let a := fun i : Tick r => (z i.1,i.2.val)
  have t : Budget (fun i : Tick r => W i.1) := fun _ => v _
  exact ((show Fixed F (fun x : (Input F × Counter.Window) × ℕ =>
    (x.1.2,(row x.1.1 x.2).1)) by circuit).paid a t).seq
      (Counter.paid_emit t fun _ => le_rfl)

include u w

theorem paid_tree : Paid F s (tree ∘ s) T :=
  pay_scatter (show Fixed F (fun x : Summary F => width x.1) by circuit)
    (show Fixed F (fun x : Summary F × ℕ => base x.1.1+x.2) by circuit)
    (show Fixed F (fun x : Summary F × ℕ =>
      Counter.Fork.form (handle x.1.1) (read x.1 x.2).1 (serial x.1 x.2)) by
        unfold Counter.Fork.form Counter.Fork.links TagTree.branch TagTree.leaf; circuit)
    (show Fixed F (fun x : Summary F => old x.1) by circuit) u w

theorem paid_rates : Paid F s (rates ∘ s) T :=
  (show Fixed F (fun x : Summary F => width x.1) by circuit).payTab (Fixed.int 0)
    (show Fixed F (fun x : Summary F × ℕ => price x.1 x.2) by unfold price read; circuit)
    s u w

theorem paid_codes : Paid F s (codes ∘ s) T :=
  (show Fixed F (fun x : Summary F => width x.1) by circuit).payTab
    (show Fixed F (fun _ : Summary F => (((0,0),0,0) : Fix F)) by circuit)
    (show Fixed F (fun x : Summary F × ℕ => code x.1 x.2) by unfold code read; circuit)
    s u w

end NR15.Flag.Ordered.Pale.Batch

