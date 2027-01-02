import NR15.Flag.CopperGate
/-! Charging clipped and restricted wire programs to the actual
solver fee, independently of the highest global address. -/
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

variable [Nonempty (Wing d b)] {n : ℕ} {V : Roster.Sheet F}
    {J : Relay.Solver F} {X : Bundle.Packet} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c₀ : Core J d b j α tag n X V μ A₀)
    (b₀ : Core.View d b j n V)
    {γ : (ℤ × ℤ × ℤ) × Mem F × ℕ}
local notation "count₀" => (Fintype.card (Cells d))
local notation "fee₀" => (NR15.Root.TF.fee heavy₀ (charcoal d) count₀)
local notation "unit₀" => (NR15.Root.TF.scale count₀)
local notation "controls₀" => (((V,n,height₀),γ) : Control F)


include c₀ b₀
theorem within : Within controls₀ (3*(fee₀:ℝ)) := by
  have p : 1 ≤ (fee₀:ℝ) := Nat.one_le_cast.mpr
    ((Nat.succ_pos _).trans_le (Relay.above _ _ _))
  have e : (count₀:ℝ) ≤ fee₀ := Nat.cast_le.mpr ((Nat.le_succ _).trans (Relay.above ..))
  have m : V.1.1 = (d b).n := by rw [← c₀.ids];exact c₀.prior.len
  have w : Wires.len V.2.1.1 ≤ count₀ :=
    b₀.bill.valid.correct.size.trans_le (Nat.le_of_succ_le b₀.bill.accepted.size.le)
  have h : (↑(Wires.outside V.2.1).1:ℝ) ≤ fee₀ := by
    rw [b₀.bill.valid.small.other.2]
    have l := card_le_card (sdiff_subset (s:=range (Wires.len V.2.1.1))
      (t:=((heavy₀).filter fun i => !(Wires.odd V.2.1 (j i))).image (Wires.unit V.2.1 ∘ j)))
    rw [card_range] at l
    exact (Nat.cast_le.mpr (l.trans w)).trans e
  have y : count₀+1 ≤ mass₀ :=
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans (Nat.le_add_right _ _)
  have h₀ : (↑(Wires.complete V.2.1.1).1.1:ℝ) ≤ fee₀ :=
    Nat.cast_le.mpr (b₀.bill.total.trans (Nat.mul_le_mul_right _ y))
  have q : Loom.quota heavy₀+1 ≤ mass₀ :=
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans (Nat.le_add_left _ _)
  have h₁ : (↑(Wires.plain V.2.1).1.1:ℝ) ≤ fee₀ :=
    Nat.cast_le.mpr (b₀.bill.short.trans (Nat.mul_le_mul_right _ q))
  have h₂ : (↑V.1.1:ℝ) ≤ fee₀ :=
    (Nat.cast_le.mpr (m.trans_le ((arm_size d b).symm.trans_le (card_le_univ _)))).trans e
  have h₃ : (↑(Wires.len V.2.1.1):ℝ) ≤ fee₀ := (Nat.cast_le.mpr w).trans e
  have h₄ : (↑(Numerical.Packet.intersect V.2.1).1:ℝ) ≤ fee₀ := by
    rw [(Numerical.Packet.intersect_list b₀.bill.valid.small).2]
    rw [b₀.bill.valid.small.other.2] at h
    exact (Nat.cast_le.mpr (card_filter_le ..)).trans h
  have l : (fee₀:ℝ) ≤ 3*fee₀ := by linarith
  refine ⟨h₂.trans l,h₃.trans l,h₁.trans l,h.trans l,?_⟩
  intro e
  cases e
  · change (↑(Wires.complete V.2.1.1).1.1:ℝ) + (Wires.outside V.2.1).1 + 1 ≤ _
    linarith only [h₀,h,p]
  change (↑(Wires.complete V.2.1.1).1.1:ℝ) + (Numerical.Packet.intersect V.2.1).1 + 1 ≤ _
  linarith only [h₀,h₄,p]

end NR15.Flag.Aux.Copper
