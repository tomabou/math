import NR15.Tier.WkMount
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


theorem inherited
    (a : Charted n κ χ z) (t : Charted n η χ z')
    (v : Fallen n z T y δ) (w : Patched n X y file q pin z')
    (s : LocalFolio file β X root π q B J pin G₀) (r : Region X root f (currentPin n y))
    (b₀ : Contained (currentPin n y) β) (l : Shallow N H b χ X y) (b₂ : b < b₁)
    (x : Slice.Depth n κ (Weave.marked N H b₁ χ κ) t₀) :
    Slice.Depth n η (Weave.marked N H b₁ χ η) t₀ := by
  have v₀ := (Pieces.PatchedIn.passive w s r t a v).band a t
  exact inherit_depth t v₀ (fun _ h _ u g => l.excludes
    (fun _ _ => w.follows s r b₀) t w.proper h u g b₂) x

theorem room (s : Rail.Scale n d P₀ N H R b t₀ T) (u : State n k z) (r : k ≤ 2+6*T) :
    Release.Room n d N H z := by
  have g := s.rank
  have q := s.room
  have h := s.wide
  have j := s.time
  have w : R*R ≤ H*H := Nat.mul_le_mul (by have := s.small;omega) (by have := s.small;omega)
  exact ⟨s.cap,by omega,by omega,by omega,.runs q (by omega) u.usage⟩

structure Founded (n d N H R b t T : ℕ) [NeZero n] (z : Cabinet F) : Prop where
  state : State n 2 z
  valid : ∀ i, TrueDepth (piles n z i)
  seen : Directory n d z
  wide : Wide n (logbook z)
  distinct : Cedar.Distinct n (logbook z)
  chart : Charted n (logbook z) (rowBits n d) z
  rated : Pine.Condition n (replica n (leafPrice n z) (logbook z)) (fun _ => False)
  count : Slice.Depth n (logbook z) (Weave.marked N H b (rowBits n d) (logbook z)) t

theorem Founded.pay (u : Founded n d N H R b t₀ T z) (s : Rail.Scale n d P₀ N H R b t₀ T) :
    Refit.Scatter n d N H R (4*(b+1)+5+t₀) z :=
  u.seen.scatter u.wide s (room s u.state (by omega)) u.count

theorem Founded.depth (u : Founded n d N H R b t₀ T z) : ∀ i, TrueDepth (piles n z i) := by
  exact u.valid

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
