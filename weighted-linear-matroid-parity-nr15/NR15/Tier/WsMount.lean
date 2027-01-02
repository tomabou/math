import NR15.Tier.WrMount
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

open Lobby Glass
variable {j₁ : Fin n → Fin n}

def cluster (z : Cabinet F) (i : Fin n) := {j | currentPin n z j = currentPin n z i}

theorem count_mass (N H b : ℕ) (χ : Fin n → Bool) (L : Set (Fin n)) :
    mass (Slice.sort N H b) χ L = #(Bands.rows χ L) * N + #(L.toFinset) * (H*H) := by
  have e : L.toFinset = Finset.univ.filter (fun i => i ∈ L) := by
    ext i; simp
  simp only [e,Bands.rows,Finset.card_filter] 
  simp only [Cut.mass,Finset.sum_mul,← Finset.sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  cases h : χ i <;> by_cases t : i ∈ L <;> simp [flavor,Slice.sort,h,t]

theorem mass_smaller (N H b : ℕ) (χ : Fin n → Bool) (u : X ⊆ Y) :
    mass (Slice.sort N H b) χ X ≤ mass (Slice.sort N H b) χ Y := by
  rw [count_mass,count_mass]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card (Bands.rows_sub u)))
  apply Nat.mul_le_mul_right
  exact card_le_card (by simpa using u)

structure ActiveCells (n d N H b : ℕ) (c : Upper (Fin n))
    (z : Cabinet F) (π p : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F) (raw : Grid F) : Prop where
  scope : ∀ i, π i ≠ p i → cluster z i ⊆ c.zone
  real : ∀ i, π i ≠ p i → Disjoint (cluster z i) c.hidden
  light : ∀ i, π i ≠ p i → mass (Slice.sort N H b) (rowBits n d) (cluster z i) ≤ N*b
  rows : ∀ i, π i ≠ p i → ∀ j ∈ cluster z i, ∀ k ∈ cluster z i, j.val < d →
    raw j.val k.val = J j k

structure Opened (n d N H b T : ℕ) (c : Upper (Fin n))
    (z : Cabinet F) (π p : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F) (raw : Grid F) : Prop where
  cells : ∀ i, π i ≠ p i → ∃ o, ∃ j : Fin n, i ∈ Level.cell z o j ∧
    Period.pathLength (z.2 i.val) o ≤ T ∧ Level.cell z o j ⊆ c.zone ∧
    Disjoint (Level.cell z o j) c.hidden ∧
    mass (Slice.sort N H b) (rowBits n d) (Level.cell z o j) ≤ N*b ∧
    ∀ r ∈ Level.cell z o j, ∀ k ∈ Level.cell z o j, r.val < d → raw r.val k.val = J r k

theorem Opened.visible (f : Opened n d N H b T c z π p J U)
    (z₁ : Fallen n z T y δ) : ActiveCells n d N H b c y π p J U := by
  obtain ⟨a,t⟩ := z₁.lines
  have h (i) (e : π i ≠ p i) : ∃ L, cluster y i ⊆ L ∧ L ⊆ c.zone ∧ Disjoint L c.hidden ∧
      mass (Slice.sort N H b) (rowBits n d) L ≤ N*b ∧
      ∀ r ∈ L, ∀ k ∈ L, r.val < d → U r.val k.val = J r k := by
    obtain ⟨o,j,m,l,s,r,w,k⟩ := f.cells i e
    exact ⟨_,t.interior (z₁.valid i) z₁.ready m l,s,r,w,k⟩
  constructor <;> intro i e <;> obtain ⟨L,a,s,r,w,k⟩ := h i e
  · exact a.trans s
  · exact Disjoint.mono_left a r
  · exact le_trans (mass_smaller _ _ _ _ a) w
  exact fun x l q m => k x (a l) q (a m)

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
