import NR15.Flag.Summit
import NR15.Flag.VaultRoot
import NR15.Flag.OrderedCrownBlack

/-! The ordered slots use their physical names. -/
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


def addr (θ : ∀ l, (d l).Slot → Fin N) (i : Crown.Cells d) := (θ i.1 i.2).val

theorem paint_ok (x : Cabinet F) (N : ℕ) : Paint x (Front.paint N x.1.1) := by
  intro i
  by_cases h : i.val < x.1.1.1.1.1.2 <;> simp [h,Front.paint,TF.tone,NR53.Skew.Hubs.side,Level.count]

include stack g in
theorem origin (l : H) (a : (d l).Slot) : R.ofAxis (θ l a) = l := by
  have b := (Slice.start stack).cell (R.own l) (Nat.zero_le _)
  exact show θ l a ∈ grove R l by rw [b]; exact (g l).inside a

include stack g in
theorem unique : Function.Injective (addr θ) := by
  rintro ⟨l,i⟩ ⟨k,j⟩ e
  have a : θ l i = θ k j := Fin.ext e
  have b := (origin stack g l i).symm.trans ((congrArg R.ofAxis a).trans (origin stack g k j))
  subst k
  rw [(g l).inj a]

include g in
theorem tone (i : Crown.Cells d) :
    Crown.tone d R (s₁) i = TF.tone (decide (addr θ i < Level.count x)) := by
  rcases i with ⟨l,_|a⟩
  · change (s₁) (R.hub l) = TF.tone (decide ((θ l none).val < Level.count x))
    rw [(g l).pivot]
    exact paint_ok _ _ _
  exact (g l).color a

include g in
theorem shade (i : Crown.Cells d) :
    Crown.ink d R (s₁) i = decide (addr θ i < Level.count x) := by
  rw [Crown.ink,tone g i]
  cases decide (addr θ i < Level.count x) <;> simp [TF.tone]

include r g eq stack in
theorem ledger : Crown.Valid d R x Q := fun i =>
  (g i).retrieve r stack eq

end NR15.Flag.Ordered.Bottom.Pass.Summit
