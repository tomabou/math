import NR15.Flag.TagTrace

/-! Every newly printed solver row has a certified expansion,
measured by the support size and a common child budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

variable {d b}

open NR15.Root.Flag Wires
variable {A₀ : TagTree.Array} {μ : Mem ℕ}
    {w : Sequence (Cells d) F} {e : Cells d → ℕ} {n : ℕ}
    {y : Wires.Flagged F} {K₀ : ↥(TF.Children z k) → ℕ} {tag : L → ℕ}
    {src : Fin w.length → ∀ i, (d i).Slot}
    (size : Wires.len y.1 = w.length)
    (u : ∀ j, pins (post d) (address d) (select (unit d) (src j)) = (w.get j).2)
    (seen : Reach e (post d) w y) (p₀ : Function.Injective e)
    (ready : ∀ i : Cells d, post d i ≠ i →
      TagTree.Valid A₀ n (μ (e i)) ((tagsOf i).image tag) (2 + K₀ i.1))


def proofs (y : Wires.Flagged F) (n : ℕ) (μ : Mem ℕ) (A₀ : TagTree.Array) : TagTree.Batch :=
  (((Wires.len y.1,Wires.arms y),μ),n,A₀)
local notation "Z₀" => proofs y n μ A₀

include size u seen p₀ ready in
theorem proof_at (j : Fin w.length) :
    TagTree.Valid (TagTree.add (Z₀)) (n + w.length) (n+j.val)
      ((sum (named d) (src j)).image tag)
      (2 + 2 * (w.get j).2.card + ∑ i, K₀ i) := by
  have q := seen.support _ j.isLt
  have h : j.val < TagTree.size (Z₀) := j.isLt.trans_eq size.symm
  rw [← mass_label (u j)]
  apply TagTree.Valid.mono _ (trace_bound (u j) K₀)
  apply TagTree.graft (n:=n+w.length) q p₀ (D:=fun i => (tagsOf i).image tag)
    (K:=fun i => 2 + K₀ i.1) (q:=μ) (TagTree.placed h)
    (Nat.add_lt_add_left j.isLt n)
  intro i m
  exact (ready i (mem_filter.mp m).2).grow (TagTree.intact (Z₀))
    (Nat.le_add_right _ _) le_rfl

end TF
end NR15.Flag.Ordered
