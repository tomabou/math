import NR15.Tier.WlMount
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RefitRise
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


variable {U U' : Matrix (Fin n) (Fin n) F}

structure Origin (n d N H b t : ℕ) [NeZero n] (κ : Replace.Packet F) (z : Cabinet F) :
    Prop where
  chart : Charted n κ (rowBits n d) z
  wide : Wide n κ
  distinct : Cedar.Distinct n κ
  paid : Pine.Condition n (replica n (leafPrice n z) κ) (fun _ => False)
  depth : Slice.Depth n κ (Weave.marked N H b (rowBits n d) κ) t

set_option maxHeartbeats 1000000 in
theorem found
    (m₀ : Origin n d N H b₁ t₀ κ z)
    (v : Fallen n z T y δ) (r : Region X τ.root φ (currentPin n y))
    (l : Shallow N H b (rowBits n d) X y) (b₂ : b < b₁)
    (q₀ : Beginning m τ φ X₀ H₀ L d T z K) (width : (Repair.printed y).1 = (n,d))
    (j : leafPrice n y = leafPrice n z) (s₀ : ∀ i, TrueDepth (piles n y i))
    (t : Restored (invoice y τ L J) (currentPin n y)
      (evalAt n y.1.1.1.2) (piles n y) C D (z',V))
    (g : Graded J (rowBits n d) Bool.not)
    (y₀ : State n 2 z')
    (a : Supply w a₀ α U p A₀) (c : Canonical w n W)
    (iss : Uncut.Issuer F) (h : HotSolves solver) (u : Review.allWarm w α)
    (t₀' : Service solver w a₀ α β p q A₀ B G D₁ O)
    (p₀ : Patched n X y file q pin z')
    (s : LocalFolio file β X τ.root (finalPrices solver w n) q B U' pin G₀)
    (b₀ : Contained (currentPin n y) β)
    (k : file = ledger n w.file.rows labels (jobOut solver w)) :
    Founded n d N H R b₁ t₀ T z' ∧ Slice.fullTable (logbook z') J = transport D C := by
  have f : ∀ i ∉ X₀, (piles n y i).2.1 = 0 := by
    intro i x
    change depthOf y i = 0
    rw [v.height,show depthOf z i = 0 from q₀.flat i x,Nat.zero_sub]
  obtain ⟨γ,P,A₀,w₀⟩ := photograph q₀.task t width y₀ f s₀
  obtain ⟨o,e,p⟩ := Pieces.assembled t₀' a c iss h u w₀.taped w₀.sorted w₀.legal p₀ s r k
    m₀.chart v j m₀.wide m₀.distinct m₀.paid
  obtain ⟨M,a₁,_⟩ := t.table
  have d₀ := w₀.directory q₀.task a₁.tolls.2 (from_stage a₁ w₀.width y₀) o e g p
  have d₁ := inherited m₀.chart w₀.taped v p₀ s r b₀ l b₂ m₀.depth
  exact ⟨⟨y₀,w₀.roots.valid,d₀,o,e,w₀.taped,p,d₁⟩,w₀.line⟩

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
