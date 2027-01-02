import NR53.LapwingScreenPaired
import NR53.GrebeFirstField
import NR53.InitLabPeriodGateOld

/-! Recover the exact set of real axes from the slots read by the physical entrance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}

open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Spin.Deferred.Ledger UpperFile
variable {d h : ℕ} {S₀ : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S₀) n}
  {costs : Fin m → ℤ} {J₀ : Selection m} {L₀ : Prices d h}

open Packing Recovery Phys.Bands.Level Tables
variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {B₀ : Base V₀ n} {depth : V₀ → ℕ} {H₀ r₀ D₀ : ℕ} {x₀ : Cabinet F}
  {stack : IndexStack F} {R₀ : Region} {ν : V₀ → R₀.H}
  {P₀ : V₀ → Tagged F (Fin n) (Fin m)} {C₀ : Matrix (Fin n) (Fin n) F}
  {τ₀ : Fin n → Fin m → Prop} {s₀ : Fin n → ℤ} {g₀ : V₀}

open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {K₀ : Mat F d m} {b : Addr} {u₀ : Mem ℕ} {shape : Fin n → Spin.Structure (Fin n)}
  {span₀ : Fin n → ℕ} {y₀ : Cabinet F}
open Ordinary Recovery.Extract Substitute.Pool Rack
variable [Fintype U] {D₁ : Family F (Fin n) U} {R₁ : Hubs D₁ G} {T₁ : Set G}
  {δ : ℝ} {p₁ : Recovery.Book.Solver F}
  {H N r t₀ : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₁ : G → Tagged F (Fin n) (Fin (m+n))}
  {board : Tableau F} {l : Answer} {opt : ℕ × ℕ × Bool}
  {g₁ : Fin n → Prop} {q₁ : Fin n → Fin n} {ι : ↥(chosen d l.2) → Fin n}
  {z₀ : Depot F} {τ₁ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}

theorem Projection.gate_names
    (src : Source K₀ costs (chosen m l.1) (chosen d l.2) τ₁ C₀ s₀ z₀)
    (ch : Branched.Chart K₀ costs (chosen m l.1) (chosen d l.2) L₀ z₀ R₁ pieces g₁ q₁ ι) :
    (∀ i, g₁ i ↔ dummyRow τ₁ i) ∧ (∀ j, q₁ (ι j) = Restart.Units τ₁ j) := by
  refine ⟨?_,fun j => (src.filed.named ch j).1⟩
  intro i
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := ch.pins.all i h
    exact ⟨j,(src.filed.named ch j).2⟩
  rintro ⟨j,rfl⟩
  rw [← (src.filed.named ch j).2]
  exact ch.pins.marked j

theorem Projection.scope_initial
    (src : Source K₀ costs (chosen m l.1) (chosen d l.2) τ₁ C₀ s₀ z₀)
    (ch : Branched.Chart K₀ costs (chosen m l.1) (chosen d l.2) L₀ z₀ R₁ pieces g₁ q₁ ι)
    (st : Stock.Stage R₁ y₀ c t₁ b u₀ root board g₁ q₁ d l
      (fun i => q₁ (ι i)) opt H N t₀) :
    Stock.scope R₁ (others R₁ g₁) = Restart.realm τ₁ := by
  have a := Projection.gate_names src ch
  exact Bound.entry_scope st.request a.1 a.2

end NR53.Branched.Rescan.Period
