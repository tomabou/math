import NR15.Flag.CopperStage
import NR15.Flag.CopperIssued
/-! Success postcondition for one heavy transfer. -/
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


open NR53.Phys.Bands
variable [Fintype U] {x : Cabinet F} {g : ℕ} {Y : Publication F N L}
    (r : Scene x A τ f pay Y g T z q k d)
    (a₀ : Setup d b v j loc α tag u)
    (docked : TF.Docked d b v j α tag (request u))
    {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (thick : 2 ≤ Fintype.card (Cells d) - 1)
    (arm : ∃ i ∈ stems z b.val, i ≠ R.hub k)
    [Nonempty (Wing d b)]
    {P₁ : Torch.Page F} {ξ : Mem ℕ} {t : ℤ} {i₁ : ℕ} {y : Reply F}

local notation "fee₀" => (NR15.Root.TF.fee heavy₀ (charcoal d) (Fintype.card (Cells d)))
local notation "order₀" => ((u,P₁,ξ,t,i₁) : Order F)
local notation "costs₀" => (threshold₀,Drain.before R p h (z.hubs.hub b.val),p (R.hub k)+height₀)
local notation "limit₀" => (Prod.fst (Prod.fst (Prod.snd (Prod.snd u))))
local notation "gain₀" => (3*fee₀+Prod.fst (Torch.seats P₁) : ℕ)


theorem raise {t t' : ℝ} (h : Runs J u y t) (l : t ≤ t') : Runs J u y t' := by
  obtain ⟨n,s,w,h,g,c,v,a⟩ := h
  exact ⟨n,s,w,h,g.trans l,⟨⟨c.lo.trans l,c.total.trans l,c.full.trans l,
    c.black.trans l,c.heavy.trans l⟩,c.unit,c.pay.trans l,c.other.trans l,c.width⟩,v.trans l,a⟩

include a₀ in
theorem command_eq : command (order₀,y) =
    ((y.1.1,limit₀,height₀),costs₀,y.1.2,i₁) := by
  change ((y.1.1,limit₀,u.2.2.1.2),(u.2.1.2.2.2,(Deck.row source₀ u.1.2).1.2.2,
    u.2.1.2.2.2+↑u.2.2.1.2+↑u.2.2.1.2),y.1.2,i₁) = _
  rw [a₀.duration,a₀.price,a₀.chosen,a₀.root.price,upper_price]
  simp only [sub_add_cancel]
  rfl

include r a₀ docked ok thick arm
theorem done :
    ∃ y : Reply F, Built J order₀ (y,entry (order₀,y)) gain₀ ∧ y.1.2 = basis u ∧
      Core J d b j α tag limit₀ (Deck.chosen job₀).2 y.1.1 y.2.1 u.2.2.2 ∧
      y.2.2 = Core.block y.1.1 limit₀ y.2.1 u.2.2.2 height₀ ∧
      TagTree.Agrees u.2.2.2 y.2.2.2.2 limit₀ ∧
      ∃ m : Core.View d b j limit₀ y.1.1,
        Core.Arrived q α tag (Deck.chosen job₀).2 y.2.1 u.2.2.2 m := by
  obtain ⟨y,p,a,c,g,v⟩ := issued r a₀ docked ok thick arm
  obtain ⟨b₁,h⟩ := c.received r ok
  refine ⟨y,?_,a,c,g,v,b₁,h⟩
  refine ⟨raise p ?_,?_,?_,rfl⟩
  · exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_add_right _ _))
  · change Within (command (order₀,y)) _
    rw [command_eq a₀]
    have d := within (γ:=(costs₀,y.1.2,i₁)) c b₁
    have l : 3*(fee₀:ℝ) ≤ gain₀ := by push_cast;exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact ⟨d.rows.trans l,d.span.trans l,d.plain.trans l,d.outer.trans l,
      fun e => (d.cost e).trans l⟩
  exact Nat.cast_le.mpr (Nat.le_add_left _ _)

end NR15.Flag.Aux.Copper

