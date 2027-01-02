import NR15.Flag.ScriptCharge

/-! Costed replay on every legal track. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Script
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}
    {G H : Mem F}
variable {X : Trial F} {A : Track F} {v : Static.Answers F}

variable {b : ι → Trial F} {R K : ι → ℕ}

theorem pays (d : 0 < δ) (u : ∀ i, Compact (b i).1 (R i))
    (p : ∀ i, Set.InjOn (b i).2.1.2 (range (b i).2.1.1))
    (h : ∀ i, (b i).1.1 ≤ K i) :
    Paid F b (run ∘ b) (fun i => bill δ (R i) (K i) (b i).1.1 (b i).2.1.1) := by
  refine paid d (fun i => (u i).permit (p i)) ?_ ?_ (fun i => (u i).bound d (h i))
  · intro i
    refine le_trans ?_ (billed d)
    exact le_add_of_nonneg_left (by positivity)
  intro i
  refine le_trans ?_ (billed d)
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

end NR15.Flag.Script
