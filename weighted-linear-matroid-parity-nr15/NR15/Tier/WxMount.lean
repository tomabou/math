import NR15.Tier.WwMount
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

structure JoinedAt (n d b W : ℕ) [NeZero n] (solver : Sparse.Input F → Sparse.Stage F)
    (w : Review.Data F) (c : Upper (Fin n)) (τ : Account n)
    (φ : Fin n → Fin n) (z : Cabinet F) (μ : Mem Bool) (X : Set (Fin n))
    (C : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (G D : Matrix (Fin n) (Fin n) F)
    (a₀ : Layout p₁ Λ n) (α β : Spin.Structure (Fin n))
    (P : FamilyOut F (Fin n)) (A₀ E B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (p q : Fin n → ℤ) (O : Form F (Fin n → F))
    (M' : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  posting : Posting z τ φ c.hidden X C (ambient X (currentPin n z) (Uncut.change C M)) M w a₀
  extracted : Extracted z μ X τ.root (Uncut.change C M) M α P A₀
  intro : Intro w a₀ α z (ambient X (currentPin n z) (Uncut.change C M)) p A₀ E 1
  service : Service solver w a₀ α β p q E B G D O
  positioned : Positioned z C M X (ambient X (currentPin n z) (Uncut.change C M)) β q B G D M'
  canonical : Canonical w n W
  warm : Review.allWarm w α
  width : w.file.rows = d
  cap : w.cap = b
  marked : Marked X μ

set_option maxHeartbeats 1500000 in
theorem MiddleLayer.join (m : MiddleLayer n d N H b W c τ φ y X C M buf)
    (j : X = chosen (currentPin n y) (leafPrice n y) τ.base)
    (v : Fallen n z T y δ) (a : Pinnacle.Origin n d N H b₁ t₀ κ z)
    (t : leafPrice n y = leafPrice n z) (iss : Uncut.Issuer F) (h : HotSolves solver) :
    ∃ (p₁ : ℕ) (a₁ : Layout p₁ (∅ : Selection 0) n), ∃ α β P A₀ E B p q O G D M',
      JoinedAt n d b W solver (command n d b y buf) c τ φ y (active n y buf)
        X C M G D a₁ α β P A₀ E B p q O M' := by
  have u := m.order
  unfold Authorized at u
  dsimp only at u
  obtain ⟨p',l,α,β,Y,A,E,B,p,q,G,D₀,D₁,O,M',r₀,t₀,v₀,w₀,g⟩ := u.ready iss h
  have eq := alike u v₀ t₀ v a m.clip t
  subst D₀
  rw [Matrix.mul_one] at g
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,r₀,t₀,v₀,w₀,g,u.canonical v₀ m.clip m.space,
    warm u j t₀.zone,rfl,rfl,u.lot.marked⟩

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
