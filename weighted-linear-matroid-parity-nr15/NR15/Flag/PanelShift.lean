import NR15.Flag.PanelApply

/-! One multiplication result is added into the sparse named
array in time proportional to its area. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}

open Numerical
namespace Change
variable {x : ι → Change F}

theorem paid_line {z : ι → Change F × ℕ} (b : Budget T)
    (w : ∀ i, ((aim (z i).1).1:ℝ) ≤ T i) :
    Paid F z (fun i => line (z i).1 (z i).2) T :=
  pay_scatter (show Fixed F (fun q : Change F × ℕ => (aim q.1).1) by circuit)
    (show Fixed F (fun q : (Change F × ℕ) × ℕ => (aim q.1.1).2 q.2) by circuit)
    (show Fixed F (fun q : (Change F × ℕ) × ℕ => read q.1.1 q.1.2 q.2) by circuit)
    (show Fixed F (fun q : Change F × ℕ => old q.1 ((probe q.1).2 q.2)) by circuit) b w

theorem paid_apply (b : Budget T) (u : ∀ i, 0 < (aim (x i)).1)
    (w : ∀ i, ((probe (x i)).1:ℝ) * (aim (x i)).1 ≤ T i) :
    Paid F x (Change.apply ∘ x) T := by
  let n := fun i => (probe (x i)).1
  let U := fun i => ((aim (x i)).1:ℝ)
  let s := fun i k => scatter k (probe (x i)).2 (line (x i)) (old (x i))
  have h : Budget U := fun i => Nat.one_le_cast.mpr (u i)
  refine Paid.loop (n:=n) (s:=s) b h 1 (by simpa using w)
    (Fixed.var.fst.snd.fst.paid x b) (Fixed.var.snd.snd.fst.paid x b) ?_

  let z := fun j : Tick n => ((x j.1,j.2.val),s j.1 j.2.val)
  have v := Paid.input (F:=F) (a:=z) (T:=fun j => U j.1)
  have l := v.fst.seq (paid_line (fun j => h _) (fun _ => le_rfl))
  exact (v.pair l).thenFixed
    (show Fixed F (fun z : ((Change F × ℕ) × Grid F) × Mem F =>
      store z.1.2 ((probe z.1.1.1).2 z.1.1.2) z.2) by circuit) (fun i => h _)

end Change

abbrev Data (F : Type) := (Input F × ℕ) × Bool × Grid F

def change (x : Data F) : Change F :=
  ((x.1.1.1.1.1,x.1.1.1.1.2.1),x.2.1,x.2.2,run x.1.1 x.1.2)
def shift (x : Data F) := Change.apply (change x)

theorem paid_shift {x : ι → Data F} {n c p : ι → ℕ}
    (d : 0 < δ) (u : ∀ i, Valid (x i).1.1 (n i) (c i) (p i)) :
    Paid F x (shift ∘ x) (fun i => amount δ (x i).1.1 (n i) (c i) (p i) (x i).1.2) := by
  let T := fun i => amount δ (x i).1.1 (n i) (c i) (p i) (x i).1.2
  have b : Budget T := fun i => (u i).floor.trans (u i).more
  have z := Paid.input (F:=F) (a:=x) (T:=T)
  have r := z.fst.seq (paid_run d u (m:=fun i => (x i).1.2))
  have h : Paid F x (change ∘ x) T := (z.pair r).thenFixed
    (show Fixed F (fun q : Data F × Grid F =>
      ((q.1.1.1.1.1.1,q.1.1.1.1.1.2.1),q.1.2.1,q.1.2.2,q.2)) by circuit) b
  exact h.seq (Change.paid_apply b (fun i => ((u i).ord _ one_pos).plan.yPos)
    (fun i => ((u i).area d).trans (u i).more))

end NR15.Flag.Replay
