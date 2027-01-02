import NR15.Tier.DcStorm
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


variable {skip₀ : Set (Fin n) → Prop} {T' : ℕ}

theorem protected_time {a₁ a₂ a₃ T : ℕ} {p q : ℤ}
    (old : a₁ ≤ a₂ + T)
    (u : Reserve a₂ p a₃ q ((a₁:ℤ)-a₂))
    (v : |q-p| + (a₃:ℤ) ≤ a₁) :
    |q-p| + |(a₃:ℤ)-a₁| ≤ ((2*T:ℕ):ℤ) := by
  have x := abs_nonneg (q-p)
  rw [abs_of_nonpos (show (a₃:ℤ)-a₁ ≤ 0 by omega)]
  unfold Reserve at u
  omega

set_option maxHeartbeats 1300000 in
theorem resumetime
    (j : Arrival z T (initial n z K) τ.root J x₁ V C M)
    (u : Resumed m τ φ X H₀ c.hidden d T z x₁.cabinet z' y₁ K G D M')
    (a : Charted n κ (rowBits n d) z)
    (k : Founded n d N H R b₁ t₀ T z')
    (p : ∀ (s : Set (Fin n) → Bool → Prop), (∀ L j, skip₀ L → ¬s L j) → ∀ (i : Fin n),
      Express.amount n (logbook z') (rowBits n d) s i ≤ Express.amount n κ (rowBits n d) s i) :
    Elapsed c κ τ.base (rowBits n d) skip₀ (2*T) y₁.1 := by
  have levels := (rootbook u.full.table).valid
  obtain ⟨_,_,_,_,v,_,_⟩ := u.full.parts
  have ch := charted_raw v u.full.source levels
  have r := passage j u
  refine ⟨?_,?_,levels⟩
  · intro i e
    rw [← slots_allowance (a.slots i)]
    exact protected_time (j.spent i) (u.restored.protectedAt i e) (u.restored.time i)
  intro mask g i
  exact (Express.Span.switched k.chart ch r k.valid mask i).trans
    (Nat.add_le_add (p _ g i) (by omega))

theorem elapsed (u : Prefixes.Pass n T z y) (a : Charted n κ χ z)
    (o : ∀ i ∈ c.zone, leafPrice n z i = π i)
    (b : Charted n (logbook y) χ y)
    (r : ∀ i, TrueDepth (piles n z i)) (s : ∀ i, TrueDepth (piles n y i)) :
    Elapsed c κ π χ skip₀ (2*T) y := by
  refine ⟨?_,?_,s⟩
  · intro i e
    obtain ⟨t,m,p,_,l,f⟩ := u i
    rw [o _ (c.hidden_subset e)] at f
    have h := p.cost
    rw [← slots_allowance (a.slots i)]
    have d := abs_le.mpr (show -((T:ℤ)) ≤ (Repair.length (piles n y i):ℤ) - Repair.length (piles n z i) ∧
      (Repair.length (piles n y i):ℤ) - Repair.length (piles n z i) ≤ T by omega)
    omega
  intro mask _ i
  exact (Express.Span.switched a b u r mask i).trans (Nat.add_le_add_left (by omega) _)
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
