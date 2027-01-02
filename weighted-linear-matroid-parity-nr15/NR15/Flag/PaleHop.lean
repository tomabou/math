import NR15.Flag.CrossHop
import NR15.Flag.FloodFlags
/-! Applying the physical white transition to the active ledger. -/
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
variable {M : Fold.Panel F} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)

namespace Flood
open Pale

local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub b₀ a)
local notation "base₀" => (Level.cell x bot₀ hub₀)
local notation "all₀" => (Level.cell x top₀ hub₀)
local notation "ink₀" => (W hub₀)
variable (ws : Physical x s (Fold.bot a) (Fold.hub b₀ a) W)


variable {d₀ D₀ : Ledger F N L} {X : Fin d₀.n → Fin N → F}
    (v : Under x (Fold.bot a) (Fold.hub b₀ a) s d₀ X)
    (orig : AtCell x Y s (Fold.bot a) (Fold.hub b₀ a) d₀)
    {z₀ : Batch.Input F} {src : ℕ → L} (bill : Batch.Shape d₀ D₀ z₀ src)



open Aux Aux.Crossing Bundle
variable {u l j₀ : ℕ} {ev : Mem (Pulse.Event F)} {c back : Bool} {shift : ℤ}
    {φ : Module.Dual F V} {trial : Mem F}
    (pre : Bundle.Stores d₀ (Batch.handle z₀).1)
    (post : Bundle.Stores D₀ (Batch.run z₀).1.1)
    (correct : ∀ i : Fin d₀.n, trial i.val =
      debit x (Fold.top a) (Fold.bot a) (Fold.hub b₀ a) (d₀.price i) (X i))
local notation "before₀" => (Prod.fst (Batch.handle z₀))
local notation "after₀" => (Prod.fst (Prod.fst (Batch.run z₀)))
local notation "dest₀" => (fore b₀ a W X bill)
local notation "step₀" => ((before₀,j₀,trial,wageOn N x bot₀ hub₀,cap x top₀ bot₀ hub₀) : Transfer F)
local notation "freeze₀" => (φ (E bot₀ ink₀))
local notation "from₀" => (φ ∘ Crossing.lookup before₀ (E bot₀ ∘ X))
local notation "to₀" => (φ ∘ Crossing.lookup after₀ (E top₀ ∘ dest₀))

include pre correct o sum walk v in
theorem debit_ok (i j : ℕ) (h : located before₀ c i j) (w : trial j ≠ 0) :
    wageOn N x bot₀ hub₀ ≤ price before₀ j ∧ price before₀ j ≤ cap x top₀ bot₀ hub₀ := by
  let r : Fin d₀.n := ⟨j,h.1.trans_eq pre.len⟩
  rw [← pre.price r]
  apply debit_range (trajectory o sum walk v r) (v.price r) (v.tint _)
  rw [← correct]
  exact w

include pre post correct o sum walk v ws in
theorem debit_at (i j : ℕ) (h : located before₀ c i j) :
    from₀ i - trial j * freeze₀ = to₀ i := by
  let r : Fin d₀.n := ⟨j,h.1.trans_eq pre.len⟩
  have m := Fringe.Shape.size bill
  let r' : Fin D₀.n := ⟨Batch.width z₀+j,by have := r.isLt;change j < _ at this;omega⟩
  have e : name before₀ r.val = i := h.2.2
  have e' : name after₀ r'.val = i :=
    (Fringe.right (y:=Batch.install (Batch.bundle z₀)) h.1).1.trans e
  have y := correct r
  change trial j = _ at y
  simp only [Function.comp_apply]
  rw [← e, lookup_at pre,e,← e',lookup_at post]
  simp only [Function.comp_apply]
  rw [fore_old bill r' r rfl,old_read o sum walk ws v,map_sub,map_smul,smul_eq_mul,y]

include pre post correct o sum walk v ws
set_option maxHeartbeats 500000 in
theorem pale_hopped (p : j₀ ∉ support before₀ c)
    (e : ev u = Pale.trigger step₀ shift) :
    Hop ev u l back c before₀ after₀ from₀ to₀ (support before₀ c)
      (fun G => G j₀ = freeze₀) := by
  refine pale_hop (old_subset (X:=step₀) (Z:=Batch.install (Batch.bundle z₀)) rfl) ?_
  exact pale_pass (X:=step₀) (a:=from₀) (b:=to₀) (pin:=freeze₀) (Z:=Batch.install (Batch.bundle z₀)) rfl pre.unique e p
    (debit_ok o sum walk v pre correct) (debit_at o sum walk ws v bill pre post correct)

end Flood
end NR15.Flag.Ordered
