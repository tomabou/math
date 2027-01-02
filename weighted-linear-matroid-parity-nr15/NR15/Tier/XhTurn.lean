import NR15.Tier.XgTurn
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


def Affordable (n H b Q : ℕ) [NeZero n] (w : Review.Data F) (κ : Replace.Packet F)
    (α : Spin.Structure (Fin n)) :=
  ∃ Z, ∃ W : ℕ, (∀ i, revised w n i → i ∈ Z) ∧
    Height.Limited (orderTag n κ) α Z (W:ℤ) ∧ b*W ≤ H*Q

theorem lit_bound (n d : ℕ) : Compact.Size (Retie.lit n d) n ≤ d := by
  rw [Compact.Size,← card_range d]
  apply card_le_card
  intro i h
  have e := mem_filter.mp h
  have m := mem_range.mp e.1
  apply mem_range.mpr
  simpa [Retie.lit,m] using e.2

theorem afford {p₂ : ℕ}
    (s : Rail.Scale n d p₂ N H R b₁ t₀ T)
    (a : Affordable n H b Q₁ w strip.1 α) (bp : 0 < b) (bh : b ≤ H)
    (u : Splice.Sound n strip)
    (g : Kept (orderTag n strip.1).Known true 0 α π p (signs (rowBits n d)) P A₀)
    (len : strip.1.1 = α.nodes) (size : strip.1.1 ≤ 10*n)
    (pages : strip.2.1.1 ≤ 6*d+2)
    (dep : Hull.HeightBound strip.1 strip.2.1 (revised w n) (6*b)) :
    Available n d N (6*H) (6*b) Q₁ w strip := by
  have cap := s.cap
  have room := s.room
  have rank := s.rank
  have dims : H*H ≤ 6*H*(6*H) :=
    Nat.mul_le_mul (by omega) (by omega)
  have col := lit_bound n d
  have v := Transit.sane g.taped len
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,dep,u,
    signal_correct w,v.address,?_⟩
  obtain ⟨Z,W,u₀,l,t⟩ := a
  have r : (fun i : Fin n => Retie.lit n d i.val) = rowBits n d := Retie.lit_bits n d
  refine ⟨α,π,p,P,A₀,Z,W,?_,len,u₀,l,?_⟩
  · rw [r]
    exact g
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ t

namespace JoinedAt
variable (s₁ : JoinedAt n d b W solver w c τ φ z μ X C M G D a₀ α β P A₀ E B p q O M')
include s₁

theorem count_rows : #(Bands.rowSet n w.lit) = d := by
  have l := s₁.posting.cap
  rw [s₁.width] at l
  rw [← small_card l]
  apply congrArg Finset.card
  ext i
  simp only [Bands.rowSet,Front.small,mem_filter,mem_univ,true_and]
  rw [show w.lit i.val = _ from s₁.intro.supply.ready.board.color i,s₁.width]
  simp [Branched.rowBits]

theorem rows : w.rows = d := by
  rw [Review.Data.rows,s₁.intro.supply.ready.width,s₁.count_rows]

end JoinedAt
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
