import NR15.Tier.XpTurn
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


structure Enterable (n d N H b : ℕ) [NeZero n] (y : Cabinet F) (buf : Buffer F) : Prop where
  size : (Repair.printed y).1 = (n,d)
  accept : Accept n (mask y (active n y buf)) (Intake.book n d y (active n y buf) buf)
  allocate : Allocate (36*N) (6*H) (4*b+5+0) n (mask y (active n y buf))
    (Intake.book n d y (active n y buf) buf) (Bar.charge (36*N) (6*H) 0)

set_option maxHeartbeats 1500000 in
theorem MiddleLayer.enter
    (m : MiddleLayer n d N H b W c τ φ y X C M buf)
    (s₁ : JoinedAt n d b W solver w c τ φ y (active n y buf) X C M G D a₀ α β P A₀ E B p q O M')
    (v : Fallen n z T y δ) (a : Origin n d N H b₁ t₀ κ z)
    (s : State n 0 y) (sc : Rail.Scale n d P₀ N H R b₁ t₀ T)
    (b₂ : b ≤ H) (l : N*b ≤ W*(H*H)) :
    Enterable n d N H b y buf := by
  have u := m.order
  unfold Authorized at u
  dsimp only at u
  have t := u.lot
  have ph : (Repair.printed y).1.1 = n := congrArg Prod.fst t.size
  have g := v.mask_economy a.chart m.clip a.distinct a.wide
    (trace_mask ph t.proper t.region u.old t.marked s.layered)
    (lit:=Retie.lit n d) (by rw [Retie.lit_bits,row_bits,t.size])
  have e := u.accepted g s.sums
  have room := sc.room
  have high := sc.large
  have wide := sc.wide
  have rank := sc.rank
  have r := m.shallow.as_size l (by omega) (by omega)
  have b₀ : SmallAll y (Intake.book n d y (active n y buf) buf) X b := by
    intro i h
    change #(Bands.rows (colors n (Retie.lit n d)) _) ≤ b
    rw [Retie.lit_bits]
    exact (r i h).1
  refine ⟨t.size,e,e.allocate u.rows (s₁.extracted.short b₀) (by omega)
    (by rw [show 6*H*(6*H) = 36*(H*H) by ring]; omega) ?_ (by omega) (by omega) (e.log (by omega))⟩
  rw [show 6*H*(6*H) = 36*(H*H) by ring]
  omega

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
