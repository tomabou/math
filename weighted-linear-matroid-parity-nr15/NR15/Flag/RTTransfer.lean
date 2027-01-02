import NR15.Flag.RTSignal
import NR15.Tier.SwTest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Z Z' : List (Fin n)} {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
  {S : Finset (Fin n)}
local notation "r₀" => Old.replay τ y H₀
local notation "c₀" => rowBits n (Refill.File.rows y)

variable {w : ℤ} {e : Ext F (Fin n → F)}
open Wedge.Spin.Deferred.Circuit

theorem via (v : Reaches p w (push W e)) (a : Repair.Carries p p' D)
    (t : Pulls D M W) : Reaches p' w (push M e) := by
  have g : (Matrix.toLin' Dᵀ).comp M = W := by
    apply LinearMap.ext
    exact t
  rw [← g, compose] at v
  apply v.through
  intro i j u
  apply a i j
  rw [Matrix.toLin'_apply] at u
  change Dᵀ j ⬝ᵥ axis F i ≠ 0 at u
  rwa [dot_axis, Matrix.transpose_apply] at u

theorem change_weight (v : ∀ i, init i ≤ π i + 8) (Z : List (Fin n)) :
    weight init Z ≤ weight π Z + 8 * Z.length := by
  induction Z with
  | nil => simp [weight]
  | cons i Z ih =>
    rw [weight_cons,weight_cons,List.length_cons]
    have := v i
    omega

theorem responded (h : Footprint false κ β (Recording.label τ) π' p' (tones n a) J C M)
    (b : physical H₀ = J) (v : Reaches p w (push W (H₀.C (term F Z.reverse))))
    (u : Repair.Carries p p' D) (t : Pulls D M W)
    (pick : Pick β Z') (e : Z.Perm Z') (g : i ∈ Z') :
    Bounded (path (orderTag n κ) Z' 0 κ.1) (levels (orderTag n κ) i)
      (5*(weight π' Z' - w) + 4) := by
  obtain ⟨T,A₀,H,z,m,f,_,_,q⟩ := h.saved
  have r := z.clean.built
  have c := via v u t
  obtain ⟨a₁,k⟩ := Spin.term_perm (F:=F) ((List.reverse_perm Z).trans
    (e.trans (List.reverse_perm Z').symm))
  rw [k,map_smul,map_smul] at c
  have e₀ := c.scalar
  rw [Contacts.physical_unique (b.trans q.symm),← m,← apply_root r.operator r.confined.one] at e₀
  have t₁ := chain z (Refill.odd _ _) pick g (e₀.contact f)
  rwa [Nat.zero_add,← h.size] at t₁


end NR15.Flag.RT
