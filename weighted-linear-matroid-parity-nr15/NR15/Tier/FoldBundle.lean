import NR15.Tier.FoldReady
/-! Full preparation of the ledger input, from the signed task.
The frame witness and calendar are correctness parameters only. -/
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
variable {s : Passes F σ} (u : Record s)

def Fed (t : Stage F) (x : Digit.Frame F) (a : Mem F) (z : Fold.Panel F) :=
  ∃ (b : Witness t x) (e : b.Endpoint a), e.Registered ∧
    z.Ready (arrival t x a) b.τ (Witness.tag t)

theorem feed (h : 3/2 < σ) :
    ∃ Z : SignedTerminal.Job F → Fold.Panel F,
      Paced F SignedTerminal.Job.input Z
        (fun j => j.t.per σ u.degree₀) (fun j => stop j s) ∧
      ∀ j, Fed (node s j) (u.rotated j) (u.query j) (Z j) := by
  obtain ⟨Y,p,l⟩ := u.delivered h
  let Z := fun j => mounted (node s j) (u.rotated j) (u.query j) (Y j)
  have c (j : SignedTerminal.Job F) :
      ∃ b : Witness (node s j) (u.rotated j), b.One (u.query j) := by
    obtain ⟨b⟩ := (u.rotated_ok j).cert.witness
    exact ⟨b,u.tested_one j _ b⟩
  refine ⟨Z,?_,?_⟩
  · have m := pay_mounted u.query Y h.le
      (show 2 ≤ u.degree₀ by unfold degree₀;omega) c (fun i => (u.leaf_ok i).cert.pristine) l
    have a : (fun i => (node s i).bill σ u.degree₀) = (fun i => i.t.per σ u.degree₀) :=
      funext fun i => eq_bill s (last i) _
    rw [a] at m
    exact p.thenPaid m
  intro j
  obtain ⟨b,r⟩ := c j
  obtain ⟨e,m⟩ := Witness.Endpoint.register r
  exact ⟨b,e,m,Witness.mounted_ready r e (l j)⟩

end Record
end NR15.Tier.Study
