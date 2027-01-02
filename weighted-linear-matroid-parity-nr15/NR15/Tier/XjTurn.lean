import NR15.Tier.TcGlass
import NR15.Tier.XiTurn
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


theorem Shallow.as_size (v : Shallow N H b χ X z) (w : N*b ≤ W*(H*H))
    (u : 0 < N) (g₀ : 0 < H) : SizedBy X (currentPin n z) χ b W := by
  intro i h
  have a := v i h
  rw [count_mass] at a
  constructor
  · apply Nat.le_of_mul_le_mul_right _ u
    exact (Nat.le_add_right ..).trans (a.trans_eq (Nat.mul_comm _ _))
  have y (L : Set (Fin n)) (k : ∀ j, j ∈ L ↔ currentPin n z j = currentPin n z i) :
      L.toFinset = group (currentPin n z) i := by
    ext j
    simp [group,k]
  erw [y {j | currentPin n z j = currentPin n z i} (fun _ => Iff.rfl)] at a
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos g₀ g₀)
  exact (Nat.le_add_left ..).trans (a.trans w)

namespace JoinedAt
variable (s₁ : JoinedAt n d b W solver w c τ φ z μ X C M G D a₀ α β P A₀ E B p q O M')
include s₁

theorem localPrice (k₀ : w.changed.card ≤ k) : LocalBudget w n d W b k := by
  have u := s₁.intro.supply.price s₁.canonical.rise s₁.canonical.width
  rw [s₁.rows,s₁.cap] at u
  exact {u with demand := k₀}

theorem patched_budget (m : Rail.Scale n d P₀ N H R b₁ t₀ T)
    (x : Shallow N H b (rowBits n d) X z) (w₀ : N*b ≤ W*(H*H))
    (w₁ : b*W ≤ 2*N) :
    Budgeted n d (2*N) (jobOut solver w) (panelTime (2*N) H) (logFactor (2*N)) := by
  have room := m.room
  have large := m.large
  have wide := m.wide
  have rank := m.rank
  have g : Scoped α.zone (currentPin n z) (ambient X (currentPin n z) (Uncut.change C M)) :=
    by rw [s₁.extracted.zone];exact s₁.posting.away
  have e := s₁.service.dossier s₁.intro.supply g s₁.extracted.keyed s₁.posting.cap
  rw [s₁.width] at e
  have v := s₁.service.joined.sites.zone.trans s₁.posting.real.zone.symm
  refine e.budgeted (x.as_size w₀ (by omega) (by omega)) s₁.positioned.nested v w₁ ?_ ?_ (by omega)
  · have a : (jobOut solver w).2.1.1 ≤ 10*n := s₁.service.size
    omega
  have y : (jobOut solver w).2.2.1.1 ≤ 6*w.rows := s₁.service.pages
  rw [s₁.rows] at y
  omega

end JoinedAt
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
