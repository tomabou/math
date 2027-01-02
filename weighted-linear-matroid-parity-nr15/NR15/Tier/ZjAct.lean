import NR15.Tier.ZfGrid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair Matrix Finset NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k j l b r : ℕ} [NeZero n]
  {i s : Fin n} {v : F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ}


variable {X : Type} {a : ι → X} {z : ι → Book F} {m : ι → ℕ}
    {mode : ι → Bool} {g : ι → Grid F} {d r' : ι → ℕ}

theorem act_paid (p : Paid F a m T) (q : Paid F a mode T) (u : Paid F a z T)
    (v : Paid F a g T) (t : Budget T)
    (h : ∀ i, (z i).1 ≤ r' i * d i)
    (b : ∀ i, (m i:ℝ) * (r' i * (d i:ℝ) + 1) ≤ T i) :
    Paid F a (fun i => act (m i) (mode i) (z i) (g i)) T := by
  refine ((p.pair q).pair (u.pair v)).seq (pay_act _ t ?_)
  intro i
  apply le_trans _ (b i)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast h i) _) (by positivity)

end NR15.Log
