import NR15.Tier.XrCoating
import NR15.Tier.XrOrgan
import NR15.Tier.XoPairs
import NR15.Tier.WoNear
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}

variable {k' t' : ℕ} {cap : ℤ}

open NR15.Coat

open NR53.Branched.Reduce.Peel Wedge.Spin.Fold
variable {w' : Route F n (Fin n)}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Small.Screen Gauge NR53.Phys.Reader.Collect Roll
variable {y' : Refill.File F}
local notation "U₀" => Old.replay τ y H₀
local notation "V₀" => Old.replay τ y' F₀
local notation "c₀" => rowBits n (Refill.File.rows y)
local notation "z₀" => Gauge.fresh (Refill.File.tape y) π
local notation "a₀" => Gauge.charges (Refill.File.tape y) π
local notation "D₀" => Gauge.turn τ (Refill.File.tape y) π (1 : Matrix (Fin n) (Fin n) F)
local notation "p₀" => emptyPage n (Refill.File.rows y) (NR15.Small.Screen.Dual.stamp τ) (padAxes a₀ 0) (Prod.fst z₀)


theorem trimmed_source (e : Old.Source τ y r β π p π J C M)
    (d : Gauge.Trimmed τ y.tape β π p (tones n y.rows) J C M z₀ γ) :
    Old.Source τ p₀ false γ a₀ p a₀ (transport D₀ J) C (relabel M D₀) := by
  rw [Gauge.turn,mul_one]
  exact ⟨d.book,e.rows,fun i => (pad_axis a₀ 0 i).symm,d.costs,e.same,
    Sparse.paint (paint_pair (file:=y) e d.pair) e.side,fun _ => le_rfl⟩

theorem trimmed_fee (e : Old.Source τ y r β π p π J C M)
    (d : Gauge.Trimmed τ y.tape β π p (tones n y.rows) J C M z₀ γ)
    (q : RunsTo U₀ c₀ y.count) (x : FirmAt U₀ y.count i) :
    (U₀).price 0 i = a₀ i := by
  have r : Echo U₀ y.count (Old.replay τ p₀ H₀) (p₀).count i :=
    outlined (y':=p₀) q d.trace x
  have h₁ : (U₀).tall y.count i = spanAt y.tape i.val := final_length _ y H₀ i
  have h₂ : (Old.replay τ p₀ H₀).tall (p₀).count i = spanAt (z₀).1 i.val :=
    final_length _ p₀ H₀ i
  have t₀ : |a₀ i - π i| + (spanAt (z₀).1 i.val:ℤ) ≤ (spanAt y.tape i.val:ℤ) := d.spent i
  have t₁ := r.height
  have := abs_nonneg (a₀ i - π i)
  have b : |a₀ i - π i| = 0 := by omega
  exact (e.cost i).symm.trans (sub_eq_zero.mp (abs_eq_zero.mp b)).symm

end NR15.Radius
