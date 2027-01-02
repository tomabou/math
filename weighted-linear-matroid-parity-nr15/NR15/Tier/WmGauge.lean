import NR15.Tier.WmOuter
import NR15.Tier.WmProject
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}



open Gauge
variable [NeZero n]

theorem pair_slice (h : PairMap τ G) (q : Complete (Recording.label τ) L) :
    Slice (changed (forwardEquiv h.unit)) L :=
  change_inside (W:=G) (fun _ => rfl) (fun _ => rfl)
    (fun i j m => q i j (h.local_pair _ _ m))
    (fun i j m => q i j (internal_inverse h.local_pair _ _ m))

theorem gauge_distance {r' : Bool}
    (a : Built r α π p σ T A₀) (e : Paired L α)
    (o₀ : α.zone = Set.univ) (c : Wedge.Legal p σ H₀)
    (v : Built r' β π' p' σ' T' B₀) (f : Paired L β)
    (o₁ : β.zone = Set.univ) (d : Wedge.Legal p' σ' F₀)
    (z : physical (forestForm F₀ B₀) = Repair.transport G (physical (forestForm H₀ A₀)))
    (h : PairMap τ G) (q : Complete (Recording.label τ) L)
    (g : Window p p' D l) (u : Pulls D (mat B₀) (relabel (mat A₀) G)) (s : 0 ≤ l) :
    |radius L α - radius L β| ≤ 2*l := by
  obtain ⟨b,_,_,_,m⟩ := build a e
  obtain ⟨b',_,_,_,m'⟩ := build v f
  rw [o₀] at m
  have y := m.intro_slice (pair_slice h q)
  have z₁ : forestForm H₀ ((Wedge.Spin.change (forwardEquiv h.unit)).trans A₀) =
      forestForm F₀ B₀ :=
    Contacts.physical_unique ((swap_form h.unit a.confined.one).trans z.symm)
  have z₂ : ((Wedge.Spin.change (forwardEquiv h.unit)).trans A₀) 1 = 1 := by
    rw [LinearEquiv.trans_apply,swap_one,a.confined.one]
  have z₃ : Pulls D (mat B₀) (mat ((Wedge.Spin.change (forwardEquiv h.unit)).trans A₀)) := by
    rw [swap_map];exact u
  have z₄ : Pulls D⁻¹ (mat ((Wedge.Spin.change (forwardEquiv h.unit)).trans A₀)) (mat B₀) := by
    intro x
    rw [← z₃ x,mulVec_mulVec,← transpose_mul,g.forward,transpose_one,one_mulVec]
  have z₅ : Window p' p D⁻¹ l :=
    ⟨isUnit_nonsing_inv_iff.mpr g.unit,g.back,by rw [Matrix.inv_eq_left_inv g.forward];exact g.front⟩
  have k := y.nonneg
  have k' := m'.nonneg
  have w := y.limit rfl c (show 0 ≤ radius L β + 2*l by omega)
    (g.measure (g:=(changed (forwardEquiv h.unit)).chain b) (g':=b') z₂ v.confined.one z₁ z₃ (m'.complete o₁ d))
  have w' := m'.limit o₁ d (show 0 ≤ radius L α + 2*l by omega)
    (z₅.measure (g:=b') (g':=(changed (forwardEquiv h.unit)).chain b) v.confined.one z₂
      z₁.symm z₄ (y.complete rfl c))
  rw [abs_le]
  omega

end NR15.Radius
