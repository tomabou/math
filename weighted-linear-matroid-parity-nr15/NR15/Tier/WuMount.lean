import NR15.Tier.WtMount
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
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l d : ℕ}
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

variable (r : ActiveCells n d N H b c z π τ.base J U)
include r

theorem ActiveCells.sub : chosen (currentPin n z) π τ.base ⊆ c.zone := by
  rintro i ⟨j,l,m⟩
  exact r.scope j l m.symm

theorem ActiveCells.away (i) (u : i ∈ chosen (currentPin n z) π τ.base) : i ∉ c.hidden := by
  obtain ⟨j,l,m⟩ := u
  exact Set.disjoint_left.mp (r.real j l) m.symm

theorem ActiveCells.shallow : Shallow N H b (rowBits n d) (chosen (currentPin n z) π τ.base) z := by
  rintro i ⟨j,l,m⟩
  have b := r.light j l
  unfold cluster at b
  rwa [m] at b

theorem ActiveCells.space (k : N*b ≤ W*(H*H)) (e : 0 < H) :
    Order.Space n W z (chosen (currentPin n z) π τ.base) := by
  intro i v
  have u := (r.shallow _ v).trans k
  rw [count_mass] at u
  have p := (Nat.le_add_left _ _).trans u
  convert Nat.le_of_mul_le_mul_right p (Nat.mul_pos e e) using 1
  congr 2
  exact Subsingleton.elim _ _

theorem ActiveCells.admits (a : (Repair.printed z).1 = (n,d))
    (k : d ≤ n) (p : Proper n z) (w : leafPrice n z = π)
    (inc : ∀ i, π i ≤ τ.base i ∧ τ.base i ≤ π i + 8)
    (h : 0 < N) :
    Admits n d b z τ (chosen (currentPin n z) π τ.base) c.zone c.hidden c.hidden := by
  refine ⟨a,k,p,r.sub,r.away,fun i h u => r.away i u h,by rw [w];exact inc,?_⟩
  intro i v
  have u := r.shallow i v
  rw [count_mass,mul_comm N b] at u
  exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans u) h

theorem ActiveCells.given (w : Buffer F)
    (e₀ : ∀ i : Fin n, w.1.1.1 i.val = leafPrice n z i)
    (e₁ : ∀ i : Fin n, w.1.1.2 i.val = τ.base i)
    (e₂ : ∀ i ∈ c.zone, i ∉ c.hidden → w.1.2.1 i.val = (τ.root i).val)
    (e₃ : ∀ i ∈ c.zone, i ∉ c.hidden → w.1.2.2 i.val = (φ i).val)
    (e₄ : w.2 = U) :
    Stored w d z τ φ (currentPin n z) (chosen (currentPin n z) π τ.base) J := by
  refine ⟨e₀,e₁,fun i h => e₂ i (r.sub h) (r.away i h),
    fun i h => e₃ i (r.sub h) (r.away i h),?_⟩
  rintro i ⟨t,l,m⟩ j e
  rw [e₄]
  exact r.rows t l i m.symm j (m.trans e).symm

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
