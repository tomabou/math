import NR15.Flag.Vault

/-! The transfer into physical order uses at most a full
rectangle per root directory, including inactive slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Vault
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}

abbrev Frame (F : Type) := (Shelf F × ℕ) × Index

theorem paid_put {a : ι → Frame F} (b : Budget T)
    (w : ∀ i, (Bundle.count (card (a i).1.1 (a i).1.2).1:ℝ) ≤ T i) :
    Paid F a (fun i => put (a i).1.1 (a i).1.2 (a i).2) T := by
  have f := pay_scatter (a:=a)
    (show Fixed F (fun z : Frame F => Bundle.count (card z.1.1 z.1.2).1) by circuit)
    (show Fixed F (fun z : Frame F × ℕ => (card z.1.1.1 z.1.1.2).2 z.2) by circuit)
    (show Fixed F (fun z : Frame F × ℕ => mark (card z.1.1.1 z.1.1.2) z.2)
      by unfold mark; circuit)
    Fixed.var.snd b w
  exact (Paid.input.pair f).thenFixed (show Fixed F (fun z : Frame F × Index =>
    if Fold.firstAt (dir z.1.1.1) z.1.1.2 = 0 then z.2 else z.1.2) by circuit) b

theorem paid_index {a : ι → Shelf F} {U : ι → ℝ}
    (b : Budget T) (u : Budget U) (l : ∀ i, (cap (a i):ℝ)*U i ≤ T i)
    (w : ∀ i k, k < cap (a i) → (Bundle.count (card (a i) k).1:ℝ) ≤ U i) :
    Paid F a (index ∘ a) T := by
  have g : Fixed F (cap (F:=F)) := by unfold cap; circuit
  have h : Fixed F (fun _ : Shelf F => (fun _ => (0,0,0) : Index)) := by circuit
  exact Paid.loop (n:=cap ∘ a) (s:=stream ∘ a) b u 1 (by simpa using l)
    (g.paid a b) (h.paid a b) (paid_put (fun _ => u _) (fun j => w j.1 _ j.2.isLt))

end NR15.Flag.Ordered.Bottom.Pass.Vault
