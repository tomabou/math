import NR15.Flag.RelayBound

/-! A contract for the slot enumerator and bilateral probes. -/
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


structure Ready (d : ↥(TF.Children z k) → Ledger F N L)
    (b : ↥(TF.Children z k)) (e : Cells d → ℕ)
    (K₀ : ↥(TF.Children z k) → ℕ) (tag : L → ℕ) (x : Relay.Input F) : Prop where
  layout : PairGrid.Source (post d) (charcoal d) e (hubCell d b) (Relay.desk x)
  grid : PairGrid.Answers (input d) (post d) (charcoal d) e (hubCell d b) (Relay.data x)
  probe : ∀ i, x.1.1.2 (e i) = start d i
  rank : ∀ i, x.1.2.1 (e i) = order d i
  amount : ∀ i, x.1.2.2 (e i) = wages d i
  less : ∀ i, e i < Relay.limit x
  prior : Stores (d b) (Relay.heavy x)
  name : ∀ i, (Relay.heavy x).1.2 (wireKey d b i) = e (pole d b i)
  height : Relay.height x = (h (R.hub k)).1
  trace : ∀ i : Cells d, post d i ≠ i →
    TagTree.Valid (Relay.old x) (Relay.limit x) (Relay.labels x (e i))
      ((tagsOf i).image tag) (2 + K₀ i.1)

namespace Ready
variable {d b} {e : Cells d → ℕ} {K₀ : ↥(TF.Children z k) → ℕ} {tag : L → ℕ}
    {x : Relay.Input F} (a : Ready d b e K₀ tag x)
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    (binary : ∀ i, s i = 1 ∨ s i = -1)
include a

theorem members (i : Cells d) (v : i ∈ heavyArms d b) : post d i = hubCell d b := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp v
  rfl

include good binary in
theorem represents (w : Work d) : Represents d b e (Relay.request x) :=
  ⟨PairGrid.stored a.layout w.stars (opposite good binary w) a.grid,
    a.probe,a.rank,a.amount,a.less,Prod.ext rfl a.layout.heavy⟩

theorem sized (n : ℕ) :
    Relay.Sized x (NR15.Root.TF.fee (heavyArms d b) (charcoal d) n:ℝ) := by
  have t := Relay.above (heavyArms d b) (charcoal d) n
  have u := Relay.beyond (heavyArms d b) (charcoal d) n
  have v : (Relay.desk x).1.1.1 = Fintype.card (Cells d) := a.layout.total
  refine ⟨?_,?_,Nat.cast_le.mpr ((a.layout.cost_full a.members).trans u),
    Nat.cast_le.mpr ((a.layout.cost_dark a.members).trans u),?_⟩
  · exact_mod_cast (Nat.le_add_left 1 _).trans t
  · exact Nat.cast_le.mpr ((v.le.trans (Nat.le_succ _)).trans t)
  rw [a.prior.len,← arm_size]
  exact Nat.cast_le.mpr ((card_le_univ _).trans ((Nat.le_succ _).trans t))

end Ready
end TF
end NR15.Flag.Ordered

