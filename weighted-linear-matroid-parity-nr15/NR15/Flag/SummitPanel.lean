import NR15.Flag.SummitLabel

/-! Combine the two passes with the readout to expose exactly
the top flag problem to the terminal solver. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {x : Cabinet F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
  {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N} {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {z : Course.State F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  (stack : Stacked R x P)
  [Fintype U] [Fintype H] [DecidableEq H]
  (q : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2) (piles N x) P Set.univ Q)
  (safe : Safe Q Set.univ)
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  (done : Course.Finished r.sound M y (Front.paint N x.1.1) (Course.count N) z ξ γ ψ)
  {d : H → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered x y (Front.paint N x.1.1) M z ψ (R.hub l) (d l) (θ l))
local notation "v₁" => load M z N (Level.count x)
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst x))


local notation "x₁" => (fun l => Ledger.column (d l))

include r stack done g
theorem source (i : Crown.Cells d) :
    (panel (v₁)).pivot (addr θ i) = D.c ⬝ᵥ Crown.shown d R (x₁) i := by
  refine (Atlas.trial_at (U₀:=fun _ => true) r done stack (θ i.1 i.2)).trans ?_
  exact congrArg (fun v => D.c ⬝ᵥ v) ((g i.1).column i.2)

theorem contact (i j : Crown.Cells d)
    (b : Crown.ink d R (s₁) i ≠ Crown.ink d R (s₁) j) :
    (panel (v₁)).base (addr θ i) (addr θ j) =
    (matrixForm D.form).val (Crown.shown d R (x₁) j) (Crown.shown d R (x₁) i) := by
  have w : addr θ i < Level.count x ∨ addr θ j < Level.count x := by
    rw [shade g,shade g] at b
    by_contra! h
    simp [Nat.not_lt.mpr h.1,Nat.not_lt.mpr h.2] at b
  refine (Atlas.joined_at (U₀:=fun _ => true) (i:=θ i.1 i.2) (j:=θ j.1 j.2)
    r done stack w).trans ?_
  exact congrArg₂ (fun v w => (matrixForm D.form).val v w)
    ((g j.1).column j.2) ((g i.1).column i.2)

include eq q
theorem display : Crown.Panelled d (x₁) R x (addr θ) (panel (v₁)) := by
  refine ⟨keys r stack q eq g,ordering r g,pricing r g,?_,source r stack done g,
    fun i j b _ => contact r stack done g i j b⟩
  change 0 - (Fold.Panel.cabinet M).1.1.2.1 = _
  rw [r.same,zero_sub]; rfl

theorem received : Crown.Stored d R x (addr θ) (output (v₁)) :=
  Crown.packs stack (ledger r stack eq g) (fun i =>
    Shadow.shows_exact (q.data.saved.shape q.data.odd) q.labels.1.forgetful
      (ledger r stack eq g i).1) (display r stack q eq done g) (labels r g)

end NR15.Flag.Ordered.Bottom.Pass.Summit
