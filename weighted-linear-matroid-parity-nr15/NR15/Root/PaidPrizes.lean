import NR15.Root.PaidLock

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {X : Type} {x : ι → X} {t : ι → ℝ}
    {g : ι → DNS.Stack} {o : ι → Mem ℕ} {r : ι → Mem Index.Receipt}
    {B : ι → Pack F} {p : ι → Mem (ℕ × ℕ)} {e : ι → Mem DNS.Stack} {n : ι → ℕ}
    {M : ι → Mem (Wires.Principal F)} {a : ι → Mem ℕ} {L : ι → Grid F}
    {Y : ι → Mem (Tip F)}

variable (v : Paid F x B t) (b : Budget t)
    (h₁ : ∀ i, ((high (B i) - low (B i) : ℕ) : ℝ) ≤ t i)
    (h₂ : ∀ i, (size (B i) : ℝ) ≤ t i)
    (m : Paid F x g t) (h : ∀ i, ((g i).1:ℝ) ≤ t i)
    (c : Paid F x o t) (d : ∀ i, Cold (g i) (o i)) (z : Paid F x r t)

include m b h

omit m h in
include v z in
theorem paid_tally (w : Paid F x p t) (q : Paid F x n t)
    (a : ∀ i, (tally F).cycle.Runs
      (((B i,r i,p i),n i),page (B i,r i,p i) 0) (page (B i,r i,p i) (n i))
      (1+n i+(high (B i)-low (B i))+size (B i)))
    (l : ∀ i, ((1+n i+(high (B i)-low (B i))+size (B i) : ℕ):ℝ) ≤ t i) :
    Paid F x (fun i => page (B i,r i,p i) (n i)) t := by
  have u : Paid F x (fun _ _ => ((0:ℕ),(0:F))) t :=
    (show Fixed F (fun _ : X => fun _ : ℕ => ((0:ℕ),(0:F))) by circuit).paid _ b
  exact (((v.pair (z.pair w)).pair q).pair u).seq (Job.paid (A:=(tally F).cycle)
    fun i => ⟨_,a i,l i⟩)

include v c d z
theorem paid_prizes (w : Paid F x p t) (q : Paid F x n t) (r' : Paid F x e t)
    (a : ∀ i, (tally F).cycle.Runs
      (((B i,r i,p i),n i),page (B i,r i,p i) 0) (page (B i,r i,p i) (n i))
      (1+n i+(high (B i)-low (B i))+size (B i)))
    (l : ∀ i, ((1+n i+(high (B i)-low (B i))+size (B i) : ℕ):ℝ) ≤ t i) :
    Paid F x (fun i => medals (B i) (g i)
      (prizes (B i) (r i) (o i) (p i) (n i)) (e i)) t := by
  have h₁ (i) : ((high (B i) - low (B i) : ℕ) : ℝ) ≤ t i :=
    le_trans (by exact_mod_cast (show high (B i)-low (B i) ≤ 1+n i+(high (B i)-low (B i))+size (B i) by omega)) (l i)
  have h₂ (i) : (size (B i) : ℝ) ≤ t i :=
    le_trans (by exact_mod_cast Nat.le_add_left _ _) (l i)
  exact paid_medals v b h₁ h₂ m h
    (paid_badge v b h₁ m h c d z (paid_tally v b z w q a l)) r'

end NR15.Root.Loom
