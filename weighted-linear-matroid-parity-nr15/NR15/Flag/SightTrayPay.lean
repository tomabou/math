import NR15.Flag.SightTray

/-! Work spent on the initial values is linear in the sum
of the relevant light widths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Sight
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}



abbrev Partial (F : Type) := ((Tray F × ℕ) × ℕ) × Mem F

theorem paid_pour {a : ι → Partial F} (b : Budget T)
    (w : ∀ i, ((coming (a i).1.1.1 (a i).1.2).1:ℝ) ≤ T i) :
    Paid F a (fun i => pour (a i).1.1.1 (a i).1.1.2 (a i).1.2 (a i).2) T := by
  have d : Fixed F (fun z : Partial F => (coming z.1.1.1 z.1.2).1) := by circuit
  have f : Fixed F (fun z : Partial F × ℕ =>
    base z.1.1.1.1 z.1.1.2 + (coming z.1.1.1.1 z.1.1.2).2 z.2) := by circuit
  have g : Fixed F (fun z : Partial F × ℕ =>
    z.1.1.1.1.2.2.2 z.1.1.1.2 ((coming z.1.1.1.1 z.1.1.2).2 z.2)) := by circuit
  have e : Fixed F (fun z : Partial F =>
    Sight.insert z.1.1.1 z.1.1.2 z.1.2 z.2) := by circuit
  exact pay_scatter d f g e b w

theorem paid_begin {a : ι → Tray F × ℕ} (b : Budget T)
    (w : ∀ i, (effort (a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => beginAt (a i).1 (a i).2 (size (a i).1.1.1)) T := by
  let n := fun i => size (a i).1.1.1
  let U := fun i t => ((coming (a i).1 t).1:ℝ) + 1
  let st := fun i => beginAt (a i).1 (a i).2
  have e : Fixed F (fun z : Tray F × ℕ => size z.1.1.1) := by circuit
  have p : Fixed F (fun _ : Tray F × ℕ => (fun _ : ℕ => (0:F))) := by circuit
  refine Paid.amortized (n:=n) (s:=st) (U:=U) b
    (fun _ _ _ => le_add_of_nonneg_left (by positivity)) 1 ?_
    (e.paid a b) (p.paid a b) ?_
  · intro i
    have p := w i
    unfold effort at p
    push_cast at p ⊢
    rw [one_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans p
  exact paid_pour (fun _ => le_add_of_nonneg_left (by positivity))
    (fun _ => le_add_of_nonneg_right zero_le_one)

end NR15.Flag.Ordered.Bottom.Pass.Sight
