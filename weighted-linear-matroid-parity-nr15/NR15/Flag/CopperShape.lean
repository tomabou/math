import NR15.Flag.CopperBench
import NR15.Flag.SpectrumDisplay
/-! A numerical source including addresses and the previously
installed index trees. The two matrices are verified separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR15.Flag.Ordered NR15.Run NR15.Flag.Numerical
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
open Ordered.TF
variable [Fintype L] [DecidableEq F]
    {d : ↥(TF.Children z k) → Ledger F N L} {b : ↥(TF.Children z k)}

open Bundle NR15.Root.Flag



variable {w : Cells d → Fin N → F} {Z : Fin N → F} {u : Bench F}
    {v : ChildrenAt z k → ℕ} {j : Cells d → ℕ}
    {B : Wedge.Form F (Fin N → F)}
    {E : (Fin N → F) →ₗ[F] (Fin N → F)}
    {α : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {P₀ Q₀ : Mix.Reg F N} {loc : Cells d → ℕ}


local notation "threshold₀" => (Drain.before R p h (R.hub k))
local notation "height₀" => (Prod.fst (h (R.hub k)))
local notation "source₀" => (source u)
local notation "job₀" => (request u)
local notation "desk₀" => (desk (bar u))
local notation "heavy₀" => (heavyArms d b)
local notation "mass₀" => (NR15.Root.TF.mass heavy₀ (charcoal d))


structure Setup (d : ChildrenAt z k → Ledger F N L) (b : ChildrenAt z k)
    (v : ChildrenAt z k → ℕ) (j loc : Cells d → ℕ)
    (α : ChildrenAt z k → ℕ) (tag : L → ℕ) (u : Bench F) : Prop where
  root : Deck.Source d (colorAt z k) (feeAt z k) v j (source u)
  chosen : u.1.2 = v b
  route : ∀ i, u.2.1.1 (j i) = loc i
  price : u.2.1.2.2.2 = Drain.before R p h (R.hub k)
  duration : u.2.2.1.2 = (h (R.hub k)).1
  limits : ∀ i, j i < u.2.2.1.1
  tickets : ∀ i, Resides (d i) (Deck.row (source u) (v i)).2 tag u.2.2.2 u.2.2.1.1 (α i)

namespace Setup
variable (a : Setup d b v j loc α tag u)
include a

theorem keys :
    PairGrid.Source (post d) (charcoal d) j (hubCell d b) desk₀ := by
  change PairGrid.Source _ _ _ _ (Deck.desk (Deck.build source₀)
    (Deck.row source₀ u.1.2).1.1)
  rw [a.chosen]
  exact a.root.grid b

theorem named (i : Cells d) : j i ∈ Tile.names (list (bar u)) := a.keys.present i

theorem parent (i : Cells d) : owner (bar u) (j i) = j (post d i) := a.keys.parent i

theorem wages_at (i : Cells d) :
    Copper.price (bar u) (j i) = wages d i := a.root.pay i

theorem trial_eq (i : Cells d) :
    Deck.trial job₀ (j i) =
      if threshold₀ = wages d i then u.2.1.2.2.1 (loc i) else 0 := by
  change trial (bar u) (j i) = _
  rw [trial_get (a.named i),trialAt,a.wages_at]
  change (if u.2.1.2.2.2 = _ then u.2.1.2.2.1 (u.2.1.1 (j i)) else _) = _
  rw [a.price,a.route]

theorem basis_eq (i : Cells d) :
    basis u (j i) = u.2.1.2.2.1 (loc i) := by
  change raw (bar u) (j i) = _
  rw [raw_get (a.named i),rawAt]
  exact congrArg _ (a.route i)

theorem side (i : Cells d) (m : i.1 ≠ b) :
    PairGrid.light desk₀ (j i) = true :=
  (a.keys.side i).mpr fun t => m (congrArg Sigma.fst t)

theorem mass_le : cost u ≤ 4 * mass₀ := by
  have own : ∀ i ∈ heavy₀, post d i = hubCell d b := by
    intro i h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    rfl
  have sj : small (bar u) ≤ mass₀ := by
    unfold small Tile.cells
    rw [Nat.mul_comm]
    exact a.keys.cost_full own
  have lj : large (bar u) ≤ mass₀ := by
    unfold large Tile.cells
    rw [Nat.mul_comm]
    exact a.keys.cost_dark own
  have x₁ : Fintype.card (ChildrenAt z k) ≤ Fintype.card (Cells d) :=
    Fintype.card_le_of_injective (hubCell d) fun _ _ t => congrArg Sigma.fst t
  have x₂ : Fintype.card (Cells d)+1 ≤ mass₀ :=
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans (Nat.le_add_right _ _)
  rw [cost,a.root.work]
  change Fintype.card (Cells d) + Fintype.card (ChildrenAt z k) + small (bar u) + large (bar u) ≤ _
  omega

end Setup
end NR15.Flag.Aux.Copper
