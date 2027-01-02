import NR15.Flag.DyadList

/-! Filtering all arms in the current local order by their temporal lifespan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h : ℕ} {P : ℕ → Prop}
    {ι : Type*} {T : ι → ℝ}


variable {a : ι → Menu}

def bill (z : Menu) : ℝ := ((z.2.2.1:ℝ)+1)*(2*z.2.1.1+1)

theorem width (z : Menu) : (z.2.2.1:ℝ)+1 ≤ bill z := by
  unfold bill
  nlinarith [Nat.cast_nonneg (α:=ℝ) z.2.2.1,Nat.cast_nonneg (α:=ℝ) z.2.1.1]

theorem charged (z : Menu) : 1 ≤ bill z :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (width z)

theorem paid_flags (a : ι → Menu) :
    Paid F a (flags ∘ a) (fun i => bill (a i)) := by
  let D := fun i => (2:ℝ)*(a i).2.1.1+1
  have d : Budget D := fun i => by unfold D;simp
  have t : Budget (fun i => bill (a i)) := fun i => charged _
  let n := fun i => (a i).2.2.1
  refine Paid.tabulate (n:=n)
    (f:=fun i j => selected ((a i).1,(a i).2.1,(a i).2.2.2 j)) t d 1
    (fun i => ?_) (Fixed.var.snd.snd.fst.paid a t) ((Fixed.bit false).paid a t) ?_
  · rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (d.nonneg _)
  let g := fun y : Menu × ℕ => (y.1.1,y.1.2.1,y.1.2.2.2 y.2)
  let b := fun j : Tick n => (a j.1,j.2.val)
  have h : Budget (fun j : Tick n => D j.1) := fun j => d _
  exact ((show Fixed F g by unfold g;circuit).paid b h).seq
    (paid_selected h (fun _ => le_add_of_nonneg_right zero_le_one))

theorem paid_pick (b : Budget T) (w : ∀ i, bill (a i) ≤ T i) :
    Paid F a (pick ∘ a) T := by
  have u : ∀ i, ((a i).2.2.1:ℝ) ≤ T i := fun i =>
    (le_add_of_nonneg_right zero_le_one).trans ((width _).trans (w i))
  have p := (Paid.input (F:=F) (a:=a) (T:=T)).pair ((paid_flags a).mono w)
  have e : Paid F a (positions ∘ a) T := p.seq (Fixed.enumerate
    Fixed.var.fst.snd.snd.fst (Fixed.var.fst.snd.get Fixed.var.snd) _ b u)
  let z := fun i => (a i, positions (a i))
  have v := Fixed.var (F:=F) (X:=(Menu × Ids) × ℕ)
  have q := Fixed.var.snd.fst.payTab (Fixed.num 0)
    (v.fst.fst.snd.snd.snd.get (v.fst.snd.snd.get v.snd)) z b
    (fun i => (Nat.cast_le.mpr (size _)).trans (u i))
  exact e.fst.pair ((Paid.input.pair e).seq q)

end NR15.Flag.Dyad
