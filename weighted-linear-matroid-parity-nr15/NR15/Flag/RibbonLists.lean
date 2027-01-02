import NR15.Flag.RibbonMenu

/-! Build the pivot-only script and order by linear scans. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ribbon
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h b w r o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

open NR15.Flag.Rotor
variable {d : Bundle.Fringe.Input}

variable {P : Menu} {x : Input F}
    (g : Set.InjOn (name P.1) (range (Bundle.count P.1)))
    (below : ∀ i < Bundle.count P.1, name P.1 i < n)



abbrev Lists (F : Type) := (Ids × Mem Bool) × Mem ℕ × Mem (Wires.Principal F)
def lists (F : Type) [Field F] (v : View) : Lists F :=
  ((ids v, flags v), keys v, links F v)

theorem paid {a : ι → Menu} (t : Budget T)
    (u : ∀ i, (Bundle.count (a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => lists F (view (a i))) T := by
  have v : Paid F a (view ∘ a) T :=
    Paid.input.pair (Fixed.enumerate
      (show Fixed F (fun z : Menu => Bundle.count z.1) by circuit)
      (show Fixed F (fun z : Menu × ℕ => want z.1 z.2) by circuit) a t u)
  let y := view ∘ a
  have w : ∀ i, ((y i).2.1:ℝ) ≤ T i := fun i => (Nat.cast_le.mpr (short _)).trans (u i)
  have g := (show Fixed F (fun z : View × ℕ => address z.1 z.2) by circuit)
  have n := Fixed.var.snd.fst.payTab (Fixed.num 0) g y t w
  have p := pay_scatter Fixed.var.snd.fst g (Fixed.bit true)
    (show Fixed F (fun _ : View => fun _ : ℕ => false) by circuit) t w
  have q := pay_scatter Fixed.var.snd.fst g (Fixed.var.fst.snd.snd.get Fixed.var.snd)
    (show Fixed F (fun _ : View => fun _ : ℕ => (0:ℕ)) by circuit) t w
  have l := pay_scatter Fixed.var.snd.fst g
    (show Fixed F (fun z : View × ℕ => (false,z.1.2.2 z.2,(0:ℕ),(0:F))) by circuit)
    (show Fixed F (fun _ : View => fun _ : ℕ => (false,(0:ℕ),(0:ℕ),(0:F))) by circuit) t w
  exact v.seq (((Paid.input.snd.fst.pair n).pair p).pair (q.pair l))

end NR15.Flag.Ribbon

