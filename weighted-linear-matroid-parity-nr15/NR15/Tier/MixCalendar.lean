import NR15.Tier.Capture
import NR15.Flag.OrderedTop
/-! Use the very same label history for the two pricing conventions.
Its coordinate observations are inherited through each actual
split in the history. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Origin
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {A : Matrix (Fin n) (Fin n) F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {K L : Type} [DecidableEq L] {τ : Reprice.Task K n} {f : L → K}
  {T : Set H} {J : Finset L} {pay : L → ℤ}
  {Q : H → Tagged F (Fin n) L} {u : Fin n → Fin n → F}
open NR15.Flag.Ordered

theorem calendar_physical [hu : Fintype U] (a : Alt A)
    (c : Calendar A τ f pay s R p h P T Q)
    (v : View A (Recording.label τ) h (Wedge.home R) D.B u) :
    Physical a τ f R T u Q := by
  revert hu
  induction c generalizing u with
  | leaf g b =>
    intro hu
    exact base g b a v
  | panel g _ z c ih =>
    intro hu
    obtain ⟨v',w,e⟩ := Released.withMap z (parent v) g.clean
    exact Physical.lift c.labels.1 e (ih w)

end NR15.Tier.Origin

