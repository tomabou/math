import NR15.Flag.RawCost

/-! A supported linear probe can be evaluated via raw filtered axis
queries, even if other columns of the input array are unspecified. -/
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


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



variable {y : Publication F N L} {d : Ledger F N L}
  (u : Release x A τ f pay y g T z q)
  (own : Level.Own x N)
  (sums : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))


namespace Probe
open NR15.Tier.Fold
variable {w : Bank F} (r : Known w x N)
    (t₀ : g < Level.depth x (R.hub k).val)
    (l : j ∈ Level.cell x g (R.hub k))
    {b : Fin N → F} (v : ∀ i, b i ≠ 0 → i ∈ Level.cell x g (R.hub k))

def row (N : ℕ) (c : Mem F) : Dual F (Fin N → F) :=
  dotProductEquiv F (Fin N) (fun i => c i.val)

theorem axisAt (c : Mem F) : row N c (axis F i) = c i.val :=
  dot_axis (fun i : Fin N => c i.val) _

theorem restricted {c : Mem F} {φ : Dual F (Fin N → F)}
    (a : ∀ i, b i ≠ 0 → c i.val = φ (axis F i)) : row N c b = φ b := by
  change (fun i : Fin N => c i.val) ⬝ᵥ b = _
  rw [← dot_form φ b]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : b i = 0
  · simp [e]
  exact congrArg (· * b i) (a i e)

include u r t₀ v
theorem trial_value : row N (trialAt w g (R.hub k).val) b = trial z k b :=
  restricted (fun i e => trial_read u r t₀ (v i e))

include l
theorem pair_value :
    row N (fun i => pairAt w g i j.val) b = (contact z).val b (axis F j) :=
  restricted (φ:=LinearMap.flip (contact z).val (axis F j))
    (fun i e => pair_read u r t₀ (v i e) l)

end Probe
end NR15.Flag.Ordered

