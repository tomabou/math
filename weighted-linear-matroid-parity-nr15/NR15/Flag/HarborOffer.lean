import NR15.Flag.HarborPay
import NR15.Flag.HarborMatrix

/-! Every component in the mixed readout uses the same
calendar. Exposed singleton pairs are kept at their axes. -/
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


def Answer (R : Hubs D H) (B : Pillar R f₀ → Prop) (z₀ : Depot F)
    (Q : H → Tagged F (Fin N) (Fin m)) (b : Mixed.Display F) :=
  ∃ d : Pillar R f₀ → Ledger F N (Fin m), ∃ θ v,
    Row.Valid d Q z₀ ∧ Mixed.Stored d B z₀ θ v b

include r pos done in
theorem fits (U₀ : Mem Bool) :
    Fits δ ((v₁),U₀) (work δ N (Level.count (X₁)) m) := by
  obtain ⟨a,b,c⟩ := Summit.covers pos N (Level.count (X₁))
  obtain ⟨e₁,e₂,e₃,e₄⟩ := Vault.fits r done
  have m₂ : cost δ N (Level.count (X₁)) ≤ work δ N (Level.count (X₁)) m :=
    le_add_of_nonneg_left (zero_le_one.trans (Course.covers pos _ _ _).1)
  have v := b.trans m₂
  refine ⟨⟨e₁.trans v,e₂.trans v,e₃,e₄.trans v⟩,Summit.ready r pos done U₀,
    a.trans m₂,?_⟩
  have l : 0 ≤ core N (Level.count (X₁)) := by unfold core; positivity
  exact (show core N (Level.count (X₁)) ≤ 2 * core N (Level.count (X₁)) by linarith).trans
    (c.trans m₂)

include r ok pos stack q safe w
theorem offered (all : ∀ i, R.Broad i → i ∈ others R f₀) :
    ∃ b, Proves J δ ((M,N,Level.count (X₁),m),U₀) b (work δ N (Level.count (X₁)) m) ∧
      Answer R B z₀ Q b := by
  have light := paint_ok (X₁) N
  obtain ⟨y,e,c⟩ := q.publish safe all (Slice.start stack)
  have j := q.growing (Slice.start stack) r.sound
  obtain ⟨z,ξ,γ,ψ,u,p⟩ := Course.solve light r ok c j pos
  choose d θ g using fun l : Pillar R f₀ => Vault.issued light r p stack q safe e l.val l.property
  have h := fits r pos p U₀
  have mBound : Course.price δ N (Level.count (X₁)) m ≤ work δ N (Level.count (X₁)) m :=
    le_add_of_nonneg_right (zero_le_one.trans ((Vault.floor _ _).trans
      (Summit.covers pos N (Level.count (X₁))).2.1))
  exact ⟨_,⟨z,⟨mBound,u.2⟩,h,rfl⟩,d,align θ,_,valid r stack e g,
    stored r stack q e p g w⟩

end NR15.Flag.Ordered.Bottom.Pass.Harbor
