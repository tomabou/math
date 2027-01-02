import NR15.Flag.FloodBase
import NR15.Flag.OrderedDye

/-! Physical replacement of a whole exact-grade ledger.
Only white additions and inactive roots use this expansion. -/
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



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)

variable {C : Ledger F N L} {X : Fin N → F} {b : ℤ}
    (ws : Physical x s g i W)
    (u : ∀ j, X j ≠ 0 → j ∈ Level.cell x g i)

namespace Physical

def outside (x : Cabinet F) (g : ℕ) (i : Fin N) (W : Fin N → Fin N → F) (j : Fin N) :=
  if j ∈ Level.cell x g i then W j else Skew.axis F j

include ws in
theorem ready (j : Fin N) :
    Below (wageOn N x g) (wageOn N x g j) (outside x g i W j) (Skew.axis F j) := by
  rw [outside]
  split
  next h => exact (ws j h).grade
  exact Below.same (atom_price _ _)

include ws in
theorem tint (j : Fin N) : solid s (s j) (outside x g i W j) := by
  rw [outside]
  split
  next h => exact (ws j h).shade
  exact atom_price _ _

include u
theorem same :
    Wedge.extend W X = Wedge.extend (outside x g i W) X := by
  change (∑ j, X j • W j) = ∑ j, X j • outside x g i W j
  apply sum_congr rfl
  intro j _
  by_cases h : X j = 0
  · simp [h]
  rw [outside,ite_eq_left (u j h)]

include ws
theorem in_cell : ∀ l, Wedge.extend W X l ≠ 0 → l ∈ Level.cell x g i := by
  intro l e
  change (∑ j, X j • W j) l ≠ 0 at e
  rw [Finset.sum_apply] at e
  obtain ⟨j,_,h⟩ := exists_ne_zero_of_sum_ne_zero e
  rw [Pi.smul_apply,smul_eq_mul] at h
  exact (ws j (u j (left_ne_zero_of_mul h))).inside l (right_ne_zero_of_mul h)

theorem colored (c : solid s b X) : solid s b (Wedge.extend W X) := by
  rw [same (W:=W) u]
  exact TF.lift_solid (tint ws) c

theorem graded (c : solid (wageOn N x g) b X) : Below (wageOn N x g) b (Wedge.extend W X) X := by
  rw [same (W:=W) u]
  have e : Wedge.extend (Skew.axis F) X = X := Hubs.columns X
  simpa only [e] using Below.linear (ready ws) c

omit u in
theorem under (c : AtCell x Y s g i C) :
    Under x g i s C (Wedge.extend W ∘ C.column) :=
  ⟨fun l => ws.in_cell (c.zone l),fun l => ws.colored (c.zone l) (c.valid.hues l),
    fun l => ws.graded (c.zone l) (c.valid.prices l)⟩

end Physical
end NR15.Flag.Ordered

