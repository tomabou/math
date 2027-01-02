import NR15.Tier.WmMount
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

variable {M' : (Fin n → F) →ₗ[F] (Fin n → F)}
theorem passed
    (j : Arrival z T (initial n z K) τ.root J x₁ V C M)
    (u : Resumed m τ φ X H₀ L d T z x₁.cabinet z' y₁ K J D M') :
    Prefixes.Pass n T z' y₁.1 := by
  intro i
  refine ⟨_,Int.ofNat_le.mpr ?_,u.through.paths i,u.through.reserve i⟩
  have := j.spent i
  unfold distance
  omega

theorem same_menu (a : Layout p₁ S n) (c : Upper (Fin n)) (π q σ : Fin n → ℤ) :
    shifted (Lobby.menu a c π π σ) π q = Lobby.menu a c π q σ := by
  simp only [shifted,Lobby.menu,Menu.mk.injEq,true_and,sub_self,add_zero]
  funext j l α
  apply propext
  constructor
  · rintro ⟨k,⟨e,t,rfl⟩,h⟩
    exact ⟨_,t,h⟩
  rintro ⟨e,t,h⟩
  exact ⟨_,⟨e,t,rfl⟩,h⟩


open NR53.Wedge.Spin.Deferred.Mixed

set_option maxHeartbeats 1000000 in
theorem dispatch
    (v : Revived (Lobby.menu a₀ c τ.base τ.base σ) τ φ c.zone c.hidden d k y V K J M)
    (board : Flip.Encodes (rawBoard n d V₀) J (rowBits n d))
    (j : ∀ i : Fin n, labels i.val = (effective c.zone τ.root i).val)
    (h : ∀ i : Fin n, symbols i.val = true ↔ i ∈ c.hidden) :
    ∃ ξ P E A ζ P₁ E₁ q P₂ E₂ O₁, Lobby.Docket a₀ c τ.root φ τ.base σ d y V₀ labels symbols J
      ξ P E A ζ P₁ E₁ q P₂ E₂ O₁ := by
  obtain ⟨ξ,P,E,A,t,u,_⟩ := v.parts
  have r := v.approved
  rw [same_menu] at t r
  rw [← Lobby.Match.hidden t.leaves t.zone] at h
  have x : ∀ i ∈ c.zone, ∀ k, τ.root k = τ.root i → k ∈ c.zone := by
    intro i w k g
    rw [← v.task.closed,g,v.task.closed]
    exact w
  rw [← v.origin] at board
  obtain ⟨ζ,P₁,E₁,q,P₂,E₂,O₁,d'⟩ := t.dispatch (names:=labels) (virtual:=symbols) u r v.source
    board v.task.color j h τ.fixed x v.task.partners
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,t,u⟩,t.leaves,t.zone,u.full.trans v.origin,d'⟩

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
