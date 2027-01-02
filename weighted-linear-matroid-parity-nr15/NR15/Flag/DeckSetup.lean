import NR15.Flag.DeckDock

/-! Sufficient information from the lower subtrees and the probe
passes. Components of the triangular matrix are not assumed as input. -/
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


def colorAt (z : Layer R p s h P) (k : H) (i : ↥(TF.Children z k)) :=
  s (z.hubs.hub i.val)
def feeAt (z : Layer R p s h P) (k : H) (i : ↥(TF.Children z k)) :=
  Drain.before R p h (z.hubs.hub i.val)

structure Docked (d : ↥(TF.Children z k) → Ledger F N L)
    (b : ↥(TF.Children z k)) (f : ↥(TF.Children z k) → ℕ)
    (e : Cells d → ℕ) (K₀ : ↥(TF.Children z k) → ℕ) (tag : L → ℕ)
    (u : Deck.Dock F) : Prop where
  source : Deck.Source d (colorAt z k) (feeAt z k) f e (Deck.source u)
  pick : u.1.2 = f b
  trial : ∀ i, Deck.trial u (e i) = start d i
  entries : ∀ i j : Cells d, i.1 ≠ b → charcoal d i = true ∨ charcoal d j = true →
    (if charcoal d i then (Deck.rows u).2.1 ((Deck.rows u).1 (e i)) (e j)
    else (Deck.rows u).2.2 ((Deck.rows u).1 (e i)) (e j)) = input d j i
  limit : ∀ i, e i < Deck.limit u
  height : Deck.height u = (h (R.hub k)).1
  tokens : ∀ i, Resides (d i) (Deck.row (Deck.source u) (f i)).2 tag (Deck.old u) (Deck.limit u) (K₀ i)

namespace Docked
variable {d b} {f₀ : ↥(TF.Children z k) → ℕ}
    {e : Cells d → ℕ} {K₀ : ↥(TF.Children z k) → ℕ} {tag : L → ℕ}
    {u : Deck.Dock F} (g : Docked d b f₀ e K₀ tag u)
include g

theorem chosen : Deck.chosen u = Deck.row (Deck.source u) (f₀ b) := by
  rw [Deck.chosen,g.pick]

theorem prepare : Ready d b e K₀ tag (Deck.deliver u) := by
  have y := g.source.grid b
  have q : Relay.heavy (Deck.deliver u) = (Deck.row (Deck.source u) (f₀ b)).2 :=
    congrArg Prod.snd g.chosen
  refine ⟨?_,?_,g.trial,g.source.order,g.source.pay,g.limit,?_,?_,g.height,?_⟩
  · change PairGrid.Source _ _ _ _ (Deck.desk _ (Deck.chosen u).1.1)
    rw [g.chosen]
    exact y
  · intro i j r t
    have a : i.1 ≠ b := mt (congrArg fun i => hubCell d i) r
    unfold PairGrid.probe
    have p : (Relay.data (Deck.deliver u)).1.1.2 (e i) = charcoal d i := g.source.tone i
    rw [p]
    exact g.entries i j a t
  · rw [q]; exact g.source.stores b
  · intro i
    rw [q,wing_arm]
    exact g.source.names _ _
  rintro ⟨i,_|j⟩ r
  · exact (r rfl).elim
  have p : Relay.labels (Deck.deliver u) (e ⟨i,some j⟩) =
      Bundle.token (Deck.row (Deck.source u) (f₀ i)).2 j.val := g.source.serial ⟨i,some j⟩
  rw [p]
  exact (g.tokens i).trace j

end Docked
end TF
end NR15.Flag.Ordered

