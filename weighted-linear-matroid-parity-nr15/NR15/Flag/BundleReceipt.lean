import NR15.Flag.BundleBlock

/-! Local specification consumed by the heavy chain replay, the
support dictionary and the pale suffix. -/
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


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

open Bundle NR15.Root.Flag


def readsAt (d : ↥(TF.Children z k) → Ledger F N L) (e : Cells d → ℕ)
    (u : Bool) (φ : Dual F (Fin N → F)) (M : Mem F) :=
  ∀ i, u = false ∨ charcoal d i = true → M (e i) = Direct.erase (R.hub k) φ (coords d i)

structure Receipt (d : ↥(TF.Children z k) → Ledger F N L)
    (q : z.Tops → Tagged F (Fin N) L) (e : Cells d → ℕ)
    (G : Finset (Cells d)) (x : Packet) (y : Block F) (n Z : ℕ)
    (K₀ : ↥(TF.Children z k) → ℕ) (tag : L → ℕ)
    (a : Ledger F N L) : Prop where
  seen : a.Valid (Recover.restore z.split q z.boss P k) (R.hub k) p s
  rank : a.Ranked (Recover.restore z.split q z.boss P k) (R.hub k)
  keep : Resides a y.1 tag y.2.2 (n+a.n) (tagCost d G K₀)
  flow : ∀ u, Flow x y.1 u n (Bundle.active y u)
  fee : ∀ u, Charge y.1 u n (Bundle.active y u) ((Linked.tickets (charcoal d) G u+1)*(Z+6))
  acts : ∀ u φ M, readsAt d e u φ M →
    Script.Maps (Bundle.active y u) M (Script.change (Bundle.active y u) M)
  shows : ∀ u φ M, readsAt d e u φ M →
    Shows a y.1 φ u (Script.change (Bundle.active y u) M)

  quiet : ∀ u M j, ¬Script.marked (Bundle.active y u) j →
    (j < n ∨ n + a.n ≤ j) → Script.change (Bundle.active y u) M j = M j

end TF
end NR15.Flag.Ordered


