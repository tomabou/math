import NR15.Tier.WpMount
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RailRestore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

theorem replace_even (e : α.EvenFees π) (t : ∀ i, π' i % 2 = π i % 2) : α.EvenFees π' := by
  induction α with
  | void => trivial
  | pair j i =>
    change (π' i + π' j) % 2 = 0
    change (π i + π j) % 2 = 0 at e
    have := t i
    have := t j
    omega
  | merge _ _ p q => exact ⟨p e.1,q e.2⟩
  | stretchBy _ _ z => exact z e

theorem replace_leaves (e : c.FitsLeaves π σ) (t : ∀ i, π' i % 2 = π i % 2) :
    c.FitsLeaves π' σ := by
  induction c with
  | real α => exact replace_even e t
  | cut l α =>
    exact ⟨e.1,fun x a y b => by rw [t,t];exact e.2.1 x a y b,e.2.2⟩
  | merge _ _ p q => exact ⟨p e.1,q e.2⟩
  | rise _ _ r => exact r e

theorem under
    (e : Rail.Grant task s d N H R b t₀ T z₀ V₀ W₀ D' p₀ u₁ h₁ a c f root π q Q A₀ O)
    (v : Rail.Loaded task z₀ V₀ W₀ d D' p₀ u₁ h₁ a c f π q Q A₀ O j₁ G₀)
    (w : τ.root = completed f task) (t : ∀ i, τ.base i % 2 = π i % 2) :
    Under (Lobby.menu ((Branched.layout task).restrict s) c τ.base τ.base (signs (rowBits n d)))
      τ (localPeer ((Branched.layout task).restrict s) c) c.zone c.hidden (rowBits n d) := by
  have u := e.origin v
  have h := replace_leaves u.even t
  have l := spacious e.stored.strong e.ok.leaves
  have pay : PayIn c (completed f task) τ.base τ.base := by intro i h e; rfl
  refine ⟨?_,?_,?_,fun _ _ v => v.2.2.2,?_,peer_color e.space e.ok.uniform,?_⟩
  · rw [w]
    apply serves u.separate u.labels u.space.pairs u.colors h
    intro l α x i _
    rw [sub_self,add_zero]
    exact Lobby.positive e.ok.tape.taped.built x
  · rw [w]
    intro i
    refine ⟨fun g => ?_,fun g => u.closed _ g⟩
    exact (Spin.Structure.member (Glass.sameZone u.labels g (u.fixed i))).2
  · rw [w]
    exact approved (partners_local _ c) pay u.labels h e.ok.lasting l
  · rintro _ _ _ ⟨_,x,_⟩
    exact x.below
  · rw [u.area]
    exact Lobby.partners _

theorem cleared
    (m : Lobby.Margin c κ (2*T)) (v : ∀ i, Repair.length (piles n z i) = Lobby.allowance κ i.val) :
    Clearance (Lobby.menu a₀ c π π σ) c.hidden z T := by
  rintro j l α ⟨k,h,u⟩
  obtain ⟨i,o,g⟩ := m _ _ h
  refine ⟨i,o,h.below o,?_⟩
  rw [v]
  omega

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
