import NR15.Flag.HarborSlots

/-! Conditional readout of the root metadata. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight Summit NR53.Branched
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {z₀ : NR53.Branched.Depot F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M (Branched.start z₀ 0) τ f)
  {ξ : Fold.Slot (Branched.start z₀ 0) → BasisAt F N} {γ : Fold.Slot (Branched.start z₀ 0) → TagAt N} {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {z : Course.State F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  {f₀ : Fin N → Prop} (stack : Stacked R (Branched.start z₀ 0) P)
  [Fintype U] [Fintype H] [DecidableEq H]
  [Fintype (Pillar R f₀)]
  (q : Calendar A τ f pay (Front.paint N (Branched.start z₀ 0).1.1) R (evalAt N (Branched.start z₀ 0).1.1.1.2) (piles N (Branched.start z₀ 0)) P (others R f₀) Q)
  (safe : Safe Q (others R f₀))
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  (done : Course.Finished r.sound M y (Front.paint N (Branched.start z₀ 0).1.1) (Course.count N) z ξ γ ψ)
  {d : Pillar R f₀ → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered (Branched.start z₀ 0) y (Front.paint N (Branched.start z₀ 0).1.1) M z ψ (R.hub l.val) (d l) (θ l))
local notation "v₁" => load M z N (Level.count (Branched.start z₀ 0))
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst (Branched.start z₀ 0)))
variable {B : Pillar R f₀ → Prop} {U₀ : Mem Bool}
local notation "X₁" => Branched.start z₀ 0
local notation "p₁" => (((v₁),U₀) : Dock F)
local notation "c₁" => Atlas.chosen ψ U₀
local notation "m₁" => (view (p₁))

variable (w : Mask B U₀)
local notation "q₁" => ((M,z) : Vault.Shelf F)
local notation "n₁" => Course.visits N (Level.count (X₁))
local notation "u₁" => showAt (p₁)
local notation "b₁" => (((p₁),book (v₁)) : File F)


theorem rank_at (i : Fin N) :
    Mixed.rank (u₁) i.val = if U₀ i.val then (Vault.data (q₁) i.val).1 else 0 := by
  refine (tab_in 0 (line (b₁)) i.isLt).trans ?_
  change (if U₀ i.val then tab 0 N (fun l => (Vault.data (q₁) l).1) i.val else 0) = _
  rw [tab_in _ _ i.isLt]

theorem price_at (i : Fin N) :
    Mixed.price (u₁) i.val =
      if U₀ i.val then (Vault.data (q₁) i.val).2.1 else Vault.amount M i.val := by
  refine (tab_in 0 (due (b₁)) i.isLt).trans ?_
  change (if U₀ i.val then tab 0 N (fun l => (Vault.data (q₁) l).2.1) i.val else _) = _
  rw [tab_in _ _ i.isLt]
  rfl

include stack g w
theorem row (l : Pillar R f₀) (h : B l) (a : Fin (d l).n) :
    (c₁) (align θ l a) = (d l).column a := by
  rw [Atlas.chosen,ite_eq_left (switched stack g w l h a)]
  exact (g l).column (some a)

theorem active (l : Pillar R f₀) (h : B l) (a : Fin (d l).n) :
    Mixed.rank (u₁) (align θ l a).val = Row.order d l (some a) ∧
    Mixed.price (u₁) (align θ l a).val = (d l).price a ∧
    DNS.Stack.Lists (Mixed.labels (u₁) (align θ l a).val)
      (((d l).marks a).image Fin.val) := by
  rw [rank_at,price_at,switched stack g w l h a]
  refine ⟨(g l).order a,(g l).wage a,?_⟩
  have b : Mixed.labels (u₁) (align θ l a).val = Vault.tags (q₁) (n₁) (align θ l a).val :=
    tab_in _ (Vault.tags (q₁) (n₁)) (align θ l a).isLt
  rw [b]
  exact (g l).labels a

omit stack g in
include r in
theorem inactive (i : Fin N) (h : Mixed.Raw B i) :
    (c₁) i = axis F i ∧ Mixed.rank (u₁) i.val = 0 ∧
    Mixed.price (u₁) i.val = z₀.1.1.2 i.val := by
  rw [rank_at,price_at,Atlas.chosen,(w i).mpr h]
  exact ⟨rfl,rfl,Vault.raw_wage r i⟩

end NR15.Flag.Ordered.Bottom.Pass.Harbor
