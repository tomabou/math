import NR15.Tier.WuMount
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

structure Permitted (n d N H b : ℕ) (c : Upper (Fin n))
    (τ : Account n) (φ : Fin n → Fin n)
    (z : Cabinet F) (π : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F)
    (buf : Buffer F) : Prop where
  active : ActiveCells n d N H b c z π τ.base J buf.2
  previous : ∀ i : Fin n, buf.1.1.1 i.val = π i
  next : ∀ i : Fin n, buf.1.1.2 i.val = τ.base i
  root : ∀ i ∈ c.zone, i ∉ c.hidden → buf.1.2.1 i.val = (τ.root i).val
  mate : ∀ i ∈ c.zone, i ∉ c.hidden → buf.1.2.2 i.val = (φ i).val
  rise : ∀ i, π i ≤ τ.base i ∧ τ.base i ≤ π i + 8

structure MiddleLayer (n d N H b W : ℕ) [NeZero n] (c : Upper (Fin n))
    (τ : Account n) (φ : Fin n → Fin n) (z : Cabinet F) (X : Set (Fin n))
    (C : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (buf : Buffer F) : Prop where
  order : Authorized n d b z τ φ X c.hidden C M buf
  clip : Clipped n z (Intake.active n z buf) X
  space : Order.Space n W z X
  shallow : Shallow N H b (rowBits n d) X z

set_option maxHeartbeats 1300000 in
theorem granted
    (e : Rail.Grant task s d N H R b₁ t₀ T z₀ V₀ W₀ D' p₀ u₁ h₁ a c f root π q Q A₀ O)
    (u : Received task s c τ d N H b₁ t₀ T z₀.old z W₀ K (topForm O A₀))
    (r : Arrival z T (initial n z K) τ.root (topForm O A₀) x₁ V C M)
    (l : leafPrice n z = π) (w : N*b ≤ W*(H*H))
    (p : Permitted n d N H b c τ (localPeer ((Branched.layout task).restrict s) c)
      x₁.cabinet π (topForm O A₀) buf) :
    ∃ δ, Fallen n z T x₁.cabinet δ ∧
      MiddleLayer n d N H b W c τ (localPeer ((Branched.layout task).restrict s) c)
        x₁.cabinet (chosen (currentPin n x₁.cabinet) π τ.base) C M buf := by
  obtain ⟨_,δ,a₁,a₂⟩ := r.curve
  have h : Fallen n z T x₁.cabinet δ := ⟨⟨_,a₁⟩,a₂,u.first.valid,r.typed⟩
  have eq := r.start.trans l
  have m := p.active
  have am := m.admits (r.dims u.first.width) e.scale.cap r.typed eq p.rise
    (by have := e.scale.room;omega)
  have y := m.given buf (fun i => (p.previous i).trans (congrFun eq.symm _)) p.next p.root p.mate rfl
  have alt := e.ok.values.alt
  have gr := e.ok.values.graded
  change Alt (topForm O A₀) at alt
  change Graded (topForm O A₀) (rowBits n d) Bool.not at gr
  rw [← r.physical] at y alt gr
  have g := r.trees
  rw [r.color] at g
  have u₀ := u.origin
  obtain ⟨o,g₁⟩ := y.authorized (ν:=orient task τ.root) am u.first.task g r.sums r.layered
    r.names (by rw [eq]) alt gr h u₀.chart u₀.distinct u₀.wide
    (fun i v => root_labels e.space u.first.task (am.sub v) (am.real i v))
  exact ⟨_,h,o,g₁,m.space w (by have := e.scale.large;omega),m.shallow⟩

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
