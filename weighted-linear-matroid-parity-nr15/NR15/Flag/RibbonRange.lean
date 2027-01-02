import NR15.Flag.RibbonEdge
/-! Readability at every layer of a compressed run. -/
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


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]


namespace Pale
open TF
variable {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    {d₀ : Ledger F N L} {W : Fin d₀.n → V} {p₀ : ℤ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (u : Release x A τ f pay Y g T z q)
    (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
    {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
    (pass : E g = (E (g+1)).comp (Shadow.back z))
    (free : ∀ j, d₀.column j (R.hub k) = 0)

namespace Shift


variable (w : Walk x A τ f pay s Y B E)

include o sum w in
theorem all (d : ∀ j, d₀.column j (Fold.hub b₀ a) = 0)
    (e : Edge x (Fold.top a) (Fold.bot a) (Fold.hub b₀ a) d₀ p₀ W E)
    (start : Fold.top a ≤ g) (stop : g ≤ Fold.bot a) :
    Edge x g (Fold.bot a) (Fold.hub b₀ a) d₀ p₀ W E := by
  induction g, start using Nat.le_induction with
  | base => exact e
  | succ g h ih =>
    have t : g < Level.depth x (Fold.hub b₀ a).val :=
      (Fold.resident b₀ (Fold.wide (Nat.le_succ_of_le h) stop)).1
    obtain ⟨U,H,hU,D,R,p,h₁,P,T,z,q,r,y,_⟩ := w.step g ⟨_,t⟩
    have k := r.same (j:=Fold.hub b₀ a) (Fold.resident b₀ (Fold.wide h (Nat.le_of_succ_le stop)))
    obtain ⟨b,c⟩ := unique r h stop k
    have b₁ := ih (Nat.le_of_succ_le stop)
    rw [← k] at d b₁ ⊢
    exact (lower o sum r h stop k c y d b₁).2

end Shift
end Pale
end NR15.Flag.Ordered

