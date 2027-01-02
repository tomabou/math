import NR15.Tier.FoldBundle
import NR15.Tier.OABridge
/-! Assemble the two calls to a common transfer routine. The terminal
needs only the ledger from the prepared saturated walk. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase
open NR53.Phys.Bands
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {y : Cabinet F × Grid F}
  {σ : ℝ} {k : ℕ}


namespace Record
variable {s : Passes F σ} (u : Record s) {j : OA.Transform.Program F}

theorem settle (s₀ : 3/2 < σ) (y : Root.TF.Sound F j)
    {o : SignedTerminal.Job F → Sheet F}
    (p : Paced F SignedTerminal.Job.input o (fun i => i.t.per σ k) (fun i => stop i s))
    (v : ∀ i, Issued (node s i) (u.rotated i) (u.query i) (o i)) :
    Nonempty (SignedTerminal.Solver s) :=
  u.solved (by linarith) (OA.Transform.billed j)
    (show 1 ≤ OA.Transform.factor by decide) (OA.Transform.engine y) p v

theorem via (s₀ : 3/2 < σ) (y : Root.TF.Sound F j)
    (l : ∀ Z : SignedTerminal.Job F → Fold.Panel F,
      (∀ i, Fed (node s i) (u.rotated i) (u.query i) (Z i)) →
      ∃ (o : SignedTerminal.Job F → Sheet F) (k : ℕ),
        Paid F Z o (fun i => (node s i).bill σ k) ∧
        ∀ i, Issued (node s i) (u.rotated i) (u.query i) (o i)) :
    Nonempty (SignedTerminal.Solver s) := by
  obtain ⟨Z,g,v⟩ := u.feed s₀
  obtain ⟨o,k,p,b⟩ := l Z v
  have m := g.mono (U:=fun i => i.t.per σ (u.degree₀+k))
    (fun i => task_mono _ (Nat.le_add_right ..))
  rw [show (fun i => (node s i).bill σ k) = (fun i => i.t.per σ k) from
    funext fun i => eq_bill s (last i) k] at p
  exact u.settle s₀ y (m.thenPaid (p.mono (fun i => task_mono _ (Nat.le_add_left ..)))) b

end Record
end NR15.Tier.Study
