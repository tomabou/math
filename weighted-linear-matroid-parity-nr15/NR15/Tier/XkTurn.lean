import NR15.Tier.XjTurn
import NR15.Root.MdGuided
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
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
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

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}

open NR15.Reel NR15.Shoal NR15.Log Transit
open Postorder Postorder.Split

variable {m₁ : Mem Bool} {Q₁ Q₂ : ℕ} {strip : Splice.Strip F} {V₁ V₂ : Matrix (Fin n) (Fin n) F}


structure Runnable (n d N H b W k Q₁ Q₂ : ℕ) [NeZero n] (solver : Sparse.Input F → Sparse.Stage F)
    (w : Review.Data F) : Prop where
  repair : LocalBudget w n d W b k
  width : w.file.rows = d
  panels : Budgeted n d (2*N) (jobOut solver w) (panelTime (2*N) H) (logFactor (2*N))
  former : Available n d N (6*H) (6*b) Q₁ w (previous w)
  later : Available n d N (6*H) (6*b) Q₂ w (Review.hot_output solver w).1
  shots : Review.Shots (6*b*n) (Review.woven (recorded n w) solver w)
  ledger : Review.Sizes (W*(74*k)) (b*(74*k)) (Review.archiveAll solver w)

namespace JoinedAt
variable (s₁ : JoinedAt n d b W solver w c τ φ z μ X C M G D a₀ α β P A₀ E B p q O M')
include s₁

theorem runnable (m : Rail.Scale n d P₀ N H R b₁ t₀ T) (bp : 0 < b) (bh : b ≤ H)
    (a : Affordable n H b Q₁ w w.file.tape α) (t : w.file.tape.2.1.1 = n)
    (a' : Affordable n H b Q₂ w (Review.hot_output solver w).1.1 β)
    (iss : Uncut.Issuer F) (h : HotSolves solver)
    (x : Shallow N H b (rowBits n d) X z) (w₀ : N*b ≤ W*(H*H))
    (w₁ : b*W ≤ 2*N) (k₀ : w.changed.card ≤ k) :
    Runnable n d N H b W k Q₁ Q₂ solver w := by
  obtain ⟨_,_,e⟩ := s₁.service.breakdown s₁.intro.supply s₁.canonical iss h
  have v := e.size
  rw [s₁.cap] at v
  have t₁ := Nat.mul_le_mul_left W (Nat.mul_le_mul_left 74 k₀)
  have t₂ := Nat.mul_le_mul_left b (Nat.mul_le_mul_left 74 k₀)
  exact ⟨s₁.localPrice k₀,s₁.width,s₁.patched_budget m x w₀ w₁,s₁.former m bp bh a t,
    s₁.later m bp bh a' iss h,(s₁.probe t iss h).sizes,v.old.trans t₁,v.oldRows.trans t₂,
    v.new.trans t₁,v.newRows.trans t₂⟩

end JoinedAt
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
