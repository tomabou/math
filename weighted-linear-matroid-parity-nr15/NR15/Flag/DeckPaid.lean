import NR15.Flag.Deck

/-! Time for the physical enumeration of all input slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Deck
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {L : Type} [DecidableEq L] {N n j : ℕ}
    {ι : Type} {T : ι → ℝ}


variable {a : ι → Input} {b : ι → Directory}
    (t : Budget T) (u : ∀ i, (length (a i):ℝ) ≤ T i)
    (w : ∀ i, ((b i).1.1:ℝ) ≤ T i)

include t u in
theorem paid_index : Paid F a (index ∘ a) T :=
  Flatten.paid Fixed.var.fst
    (show Fixed F width by circuit) (show Fixed F start by circuit)
    (show Fixed F address by unfold address addr; circuit)
    (show Fixed F item by unfold item value color ord amount ref; circuit) t u

include t w in
theorem paid_pick {Y : Type} {e : Y} {f : Info → Y}
    (g : Fixed F (fun _ : Directory => e)) (p : Fixed F f) :
    Paid F b (pick e f ∘ b) T :=
  pay_scatter Fixed.var.fst.fst (Fixed.var.fst.fst.snd.get Fixed.var.snd)
    ((Fixed.var.fst.snd.get (Fixed.var.fst.fst.snd.get Fixed.var.snd)).seq p) g.empty t w

include t w in
theorem paid_unpack : Paid F b (unpack ∘ b) T :=
  (((Fixed.var.fst.paid b t).pair (paid_pick t w (Fixed.bit false) Fixed.var.fst.fst)).pair
    (paid_pick t w (Fixed.num 0) Fixed.var.fst.snd)).pair
    (((paid_pick t w (Fixed.num 0) Fixed.var.snd.fst.fst).pair
      (paid_pick t w (Fixed.int 0) Fixed.var.snd.fst.snd)).pair
        (paid_pick t w (Fixed.num 0) Fixed.var.snd.snd))

theorem index_len (x : Input) : (index x).1.1 ≤ length x := by
  rw [index,Flatten.table,Flatten.size_built]
  exact sum_le_sum fun _ _ => Nat.le_succ _

include t u in
theorem paid : Paid F a (build ∘ a) T :=
  (paid_index t u).seq (paid_unpack t fun i => (Nat.cast_le.mpr (index_len _)).trans (u i))

end NR15.Flag.Ordered.Deck

