import NR15.Flag.PaleBind
import NR15.Flag.PaleIndependent

/-! A block certificate closes the parent ledger, including all
label ties. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

open TF
namespace Pale
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)



variable [Fintype L]

variable [DecidableEq F] (valid : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))


variable {path : Fin n → Entry d} {π : ↥(TF.Children z k) → ℕ}
  (order : Function.Injective π)
  (scan : Trace F (Wins π (stamp d)) (top d) path (top d ∘ path) token)

variable {b : ↥(Children z k)} {blocks : Fin n → Option (Ordered.Side (unit d) b)}
    {picks : Fin n → (d b).Slot}
  (unique : Function.Injective (zoneOf (seed:=unit d) (m:=b)))
  (low : ∀ i, π b ≤ π i)
  (cover : ∀ x, top d x ≠ 0 → ∃ q i, x = index (unit d) b q i)
  (h₀ : Blocks F (top d) (index (unit d) b) (π ∘ Pale.post b) (stamp d b) blocks picks token)
  (size : n ≤ #(Ledger.arms R k))

include a e c safe m seen order unique low cover h₀ size in
theorem traces :
    let path := src (index (unit d) b) blocks picks
    Trace F (Wins π (stamp d)) (top d) path (top d ∘ path) token := by
  have t := independent a e c safe m seen (h₀.total cover) size
  apply h₀.traces cover t
  intro e i t j v
  exact better unique order low (fun i => (boxes seen i).last) v
end Pale
end NR15.Flag.Ordered
