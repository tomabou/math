import NR15.Flag.PaleSlipFinal
import NR15.Flag.PaleSlipPay
import NR15.Flag.RibbonDisplay

/-! The numerical ticket has no contact bank. Only the
two new trial values are needed from the old scanner. -/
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)

namespace Pale
variable {a : Fold.Slot x} {b₀ : Level.Sound N x} {I : Ids}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)
  [Fintype U]
  {e : ↥(TF.Children z k) → Ledger F N (Fin m)}
  {d₀ : Ledger F N (Fin m)}


variable {V : Batch.Input F} {src : ℕ → Fin m} {n : ℕ}
  (little : ∀ l : ↥(TF.Children z k), l ≠ b →
      Dyad M x s (g+1) (z.hubs.hub l.val) (e l))


namespace Slip

def clear (M : Fold.Panel F) : Fold.Panel F :=
  ((M.1.1,fun _ _ => 0),M.2)

def remove (X : ArrayIn F) : ArrayIn F :=
  ((clear X.1.1,X.1.2),X.2)

variable {X : ArrayIn F}
  (ticket : X.1 = (M,a.val,I))
  (a₀ : Layout r.sound a I)
  (tag : ∀ j, Fold.Panel.serial M (I.2 j) < m →
    Fold.Panel.serial M (I.2 j) = (src j).val)

include r ticket a₀ tag in
theorem clear_filled :
    Filled M r.sound a I (plan (remove X)) src := by
  have v := full r ticket a₀ tag
  refine ⟨v.amount,v.base,v.finish,?_⟩
  intro t i w
  have t₀ := v.data t i w
  have c : t.val < X.1.2.2.1 := t.isLt.trans_eq (length r ticket).symm
  rw [row c] at t₀
  rw [row (X:=remove X) c]
  exact t₀

theorem clear_ticket (ticket : X.1 = (M,a.val,I)) :
    (remove X).1 = (clear M,a.val,I) := by rw [remove,ticket]

end Slip
end Pale
end NR15.Flag.Ordered

