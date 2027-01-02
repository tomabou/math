import NR15.Flag.RefitSlab
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Front NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched NR53.Branched.Refill NR53.Branched.Rescan.Period NR53.Branched.Rounds
open NR53.Phys NR53.Phys.Bands NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR15.Root Finset
open NR53.Repair.Actual.Middle.Veil NR53.Repair.Actual.Middle.Veil.Release
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d N H M g : ℕ}
    {x : Cabinet F} {δ : ℝ} {ι : Type*}
    {n₀ d₀ N₀ H₀ M₀ g₀ : ι → ℕ} {y : ι → Cabinet F}

open NR15.Watch NR53.Repair.Actual.Middle.Veil.Prefixes NR15.Run
variable {z : Cabinet F} {a : Top F} {V : Grid F} {names : Mem ℕ} {virtual : Mem Bool}
variable {z₀ : ι → Cabinet F} {a₀ : ι → Top F} {V₀ : ι → Grid F}
    {names₀ : ι → Mem ℕ} {virtual₀ : ι → Mem Bool}

set_option maxHeartbeats 900000 in
theorem paid_slab (e : 0 < δ)
    (w : ∀ i, Allowed (n₀ i) (d₀ i) (N₀ i) (H₀ i) (M₀ i) (g₀ i) (a₀ i) (y i) (z₀ i))
    (V₀ : ι → Grid F) (names₀ : ι → Mem ℕ) (virtual₀ : ι → Mem Bool) :
    Paid F (fun i => slab (n₀ i) (d₀ i) (H₀ i) (M₀ i) (a₀ i) (y i) (z₀ i)
        (V₀ i) (names₀ i) (virtual₀ i))
      (fun i => result (n₀ i) (d₀ i) (H₀ i) (M₀ i) (a₀ i) (y i) (z₀ i)
        (V₀ i) (names₀ i) (virtual₀ i))
      (fun i => expense δ (N₀ i) (H₀ i) (M₀ i)) := by
  let X := fun i => slab (n₀ i) (d₀ i) (H₀ i) (M₀ i) (a₀ i) (y i) (z₀ i)
        (V₀ i) (names₀ i) (virtual₀ i)
  let B := fun i => expense δ (N₀ i) (H₀ i) (M₀ i)
  have g := fun i => cost e (w i)
  have b : Budget B := fun i => (g i).2.2.1
  have h : ∀ i, (n₀ i : ℝ) ≤ B i := fun i => (g i).2.2.2
  have p := Paid.input (F:=F) (a:=X) (T:=B)
  have n : Fixed F (fun x : Slab F => x.1.1.1) := by circuit
  have v := n.payTab (.bit false) (show Fixed F
    (fun x : Slab F × ℕ => decide (x.2 < x.1.1.1.2)) by circuit) X b h
  have q := n.payTab (.num 0) (show Fixed F (fun x : Slab F × ℕ =>
    let m := x.1.1.2.2
    (x.1.2.2.1.2.2 x.2).2.1 - (2*(m*m)+3)) by circuit) X b h
  let _ : ∀ i, NeZero (n₀ i) := fun i => (w i).choose
  have j := (p.snd.snd.fst.fst.pair p.fst.snd).seq
    ((paid_scatter e (fun i => (w i).choose_spec.1)).mono fun i => (g i).1)
  have m := p.thenFixed (show Fixed F (fun x : Slab F => (x.1.1.1,x.1.2.1,4*x.1.2.2))
    by circuit) b
  have l := (m.pair (v.pair ((p.snd.fst.fst.pair j.fst.fst).pair
    (q.pair (j.fst.snd.pair p.snd.fst.snd))))).seq
    ((paid_exchange e (fun i => (w i).choose_spec.2)
      (fun i => (Observed.stack (n₀ i) (y i)).2.1) V₀).mono fun i => (g i).2.1)
  have r := ((p.fst.fst.fst.pair (v.pair l)).pair j.snd).pair j.fst.fst.fst
  exact ((r.pair p.snd.snd.snd).pair j.fst.fst.snd).pair j.fst.snd

end NR15.Flag.Refit
