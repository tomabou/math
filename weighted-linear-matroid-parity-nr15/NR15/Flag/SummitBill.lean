import NR15.Flag.SummitPanel
import NR15.Flag.SummitPay

/-! All logical reconstructions above are readouts of the
same paid uniform computation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {x : Cabinet F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
  {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N} {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {z : Course.State F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  (stack : Stacked R x P)
  [Fintype U] [Fintype H] [DecidableEq H]
  (q : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2) (piles N x) P Set.univ Q)
  (safe : Safe Q Set.univ)
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  (done : Course.Finished r.sound M y (Front.paint N x.1.1) (Course.count N) z ξ γ ψ)
  {d : H → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered x y (Front.paint N x.1.1) M z ψ (R.hub l) (d l) (θ l))
local notation "v₁" => load M z N (Level.count x)
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst x))


include pos
theorem covers (N R : ℕ) :
    Parcel.tax δ N R (Course.count N) ≤ cost δ N R ∧
    Vault.bill N R ≤ cost δ N R ∧ 2 * core N R ≤ cost δ N R := by
  have g := Parcel.enough pos N R (Course.count N)
  have h := Vault.floor N R
  have b : 0 ≤ core N R := by unfold core; positivity
  unfold cost
  constructor
  · linarith
  constructor <;> linarith

include r done
theorem ready (U₀ : Mem Bool) :
    Atlas.ready δ (((M,z),N,Level.count x,Course.count N),U₀) := by
  let a : Atlas.Frame F := (((M,z),N,Level.count x,Course.count N),U₀)
  exact ⟨Echo.valid (u₁:=false) (H:=Atlas.initial a) r done.book pos,
    Echo.valid (u₁:=true) (H:=Atlas.transpose a) r done.book pos⟩

include stack q eq g in
theorem fits : Fits δ (v₁) (cost δ N (Level.count x)) := by
  obtain ⟨a,b,c⟩ := covers pos N (Level.count x)
  obtain ⟨e₁,e₂,e₃,e₄⟩ := Vault.fits r done
  have u : 0 ≤ core N (Level.count x) := by unfold core; positivity
  refine ⟨e₁.trans b,⟨e₁.trans b,e₂.trans b,e₃,e₄.trans b⟩,
    ready r pos done _,a,?_,?_⟩
  · exact (show core N (Level.count x) ≤ 2*core N (Level.count x) by linarith).trans c
  rw [(keys r stack q eq g).size,card_univ,Crown.size (ledger r stack eq g) q]
  refine le_trans ?_ c
  have w := Crown.black (ledger r stack eq g) q
  change _ ≤ Level.count x at w
  rw [core,two_mul,add_comm (_*_ : ℝ),mul_comm (_+1 : ℝ) ((N:ℝ)+1)]
  gcongr

end NR15.Flag.Ordered.Bottom.Pass.Summit
