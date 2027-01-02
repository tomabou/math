import NR15.Flag.CopperDone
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



structure Quoted (u : Order F) (y : Reply F) (p : ℝ) : Prop where
  charge : (cost u.1 : ℝ) ≤ p
  frame : ∃ w ≤ p, 1 ≤ w ∧ Within (command (u,y)) w
  seats : ((Torch.seats u.2.1).1:ℝ) ≤ p

include a₀
theorem quoted {X : Bundle.Packet}
    (c : Core J d b j α tag limit₀ X y.1.1 y.2.1 u.2.2.2)
    (b₁ : Core.View d b j limit₀ y.1.1) :
    Quoted order₀ y gain₀ := by
  have b : 1 ≤ (fee₀:ℝ) :=
    Nat.one_le_cast.mpr ((Nat.succ_pos _).trans_le (Relay.above _ _ _))
  have p : cost u ≤ fee₀ := by
    rw [NR15.Root.TF.fee]
    exact a₀.mass_le.trans ((Nat.mul_comm 4 mass₀).trans_le
      (Nat.mul_le_mul_left _ (Relay.scale_le _)))
  refine ⟨Nat.cast_le.mpr (p.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans
    (Nat.le_add_right _ _))),?_,Nat.cast_le.mpr (Nat.le_add_left _ _)⟩
  rw [command_eq a₀]
  refine ⟨3*(fee₀:ℝ),?_,by linarith,within (γ:=(costs₀,y.1.2,i₁)) c b₁⟩
  exact_mod_cast (Nat.le_add_right (3*fee₀) (Torch.seats P₁).1)

end NR15.Flag.Aux.Copper
