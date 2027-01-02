import NR15.Flag.PaleFilled

/-! Read the physical fields for a particular satellite. -/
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

variable (v : Filled M b₀ a I V src)
    (h₀ : AtCell x y s (Fold.bot a) (Fold.hub b₀ a) d₀)
    (seen : Readings M b₀ a I V d₀)
    (o : Pair e b)
    (t₁ : n < I.1)
    (pos : I.2 n = (z.hubs.hub (zoneOf o).val).val)

namespace Shift

theorem constant {a b : Fin N → ℤ} {l : Fin m} {d : Ledger F N (Fin m)}
    (u : d = Ledger.initial F a b l i) (j : Fin d.n) :
    d.column j = axis F i ∧ d.marks j = {l} ∧ d.price j = a i := by
  subst d
  exact ⟨rfl,rfl,rfl⟩

include little in
theorem detail :
    ∃ (j : Fin N) (l : Fin m),
      Fold.Panel.peer M (z.hubs.hub (zoneOf o).val).val = j.val ∧
      Fold.Panel.serial M (z.hubs.hub (zoneOf o).val).val = l.val ∧
      j ∈ Level.cell x (g+1) (z.hubs.hub (zoneOf o).val) ∧
      hi o = axis F j ∧ TF.named e (zoneOf o) (Pale.pick o) = {l} ∧
      TF.wages e (TF.address e o.val) = wageOn N x (g+1) j := by
  obtain ⟨j,l,a,t,h,_,u⟩ := little (zoneOf o) (other o)
  refine ⟨j,l,a,t,h,?_⟩
  change (e (zoneOf o)).slides (Pale.pick o) = _ ∧
    (e (zoneOf o)).issues (Pale.pick o) = _ ∧
    extra _ (e (zoneOf o)).price (Pale.pick o) = _
  have w : Pale.pick o = some (TF.index e (zoneOf o) o.val.2) :=
    TF.represent _ _ _
  rw [w]
  exact constant u _

include h₀ start stop here in
theorem supported (l : d₀.Slot) (i) (t : readFace (R.hub k) d₀ l i ≠ 0) :
    i ∈ Level.cell x g (R.hub k) := by
  cases l with
  | none =>
    change axis F (R.hub k) i ≠ 0 at t
    have e : i = R.hub k := by_contradiction fun e => t (by simp [axis,e])
    rw [e,here]
    exact Fold.resident b₀ (Fold.wide start stop.le)
  | some j =>
    rw [here]
    exact Fold.persists (Fold.in_core.mpr (h₀.zone j i t)) start stop.le

end Shift
end Pale
end NR15.Flag.Ordered

