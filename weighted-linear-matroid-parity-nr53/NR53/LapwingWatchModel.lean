import NR53.LapwingPaintChoice
import NR53.LapwingModelData
import NR53.LapwingVisibleSet
import NR53.MerlinStampActual

/-! The mask stores the whole compressed selection, which matches the actual one on the visible region. -/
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
variable {K₀ : Mat F d m} {b : Addr} {wat₀ : Mem ℕ} {shape : Fin n → Spin.Structure (Fin n)}
  {span₀ : Fin n → ℕ} {y₀ : Cabinet F}
open Ordinary Recovery.Extract Substitute.Pool Rack
variable [Fintype U] {D₁ : Family F (Fin n) U} {R₁ : Hubs D₁ G} {T₁ : Set G}
  {δ : ℝ} {p₁ : Recovery.Book.Solver F}
  {H N r t₀ : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₁ : G → Tagged F (Fin n) (Fin (m+n))}
  {board : Tableau F} {l : Answer} {opt : ℕ × ℕ × Bool}
  {g₁ : Fin n → Prop} {q₁ : Fin n → Fin n} {ι : ↥(chosen d l.2) → Fin n}
  {z₀ : Depot F} {τ₁ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
open NR53.Interval
variable {k₀ : ℕ} {e₀ : ↥(chosen d l.2) → Fin n} {v : Recovery.Extract.Readout F}
  {task : NR53.Interval.Request F} {machine : Stock.Engine F k₀ δ} {panel : Tableau F}
variable {rank span tick : ℕ} {ρ₀ : Fin n → ℕ} {prior₀ : Cabinet F}
  {ans : Answer} {lab : Mem ℕ}
open NR53.Branched.Rescan.Period.Bound
variable {n₀ κ₀ : ℕ} {book : Ledger.Log F}
    {o : Ledger.Atlas F V₀ n₀ d m}
    {ι₀ : Fin n ↪ Fin n₀} {U₁ : V₀ → Act F n₀}
    {J₁ : Selection m} {Δ : Set (Fin n)} {head : Mem ℕ}
variable {img : Matrix (Fin n) (Fin n) F}

open scoped symmDiff

structure Watched (o : Ledger.Atlas F V₀ n₀ d m) (K₀ : Mat F d m)
    (costs : Fin m → ℤ) (L₀ : Prices d h) (J₀ : Selection m)
    (book : Ledger.Log F) (κ₀ : ℕ) (l : Answer)
    (τ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n)
    (c : Stock F) (y : Cabinet F) (root : Fin n → Fin n)
    (panel : Tableau F) {U G : Type} [Fintype U] {D₁ : Family F (Fin n) U}
    (R : Hubs D₁ G) : Prop where
  feasible : Feasible K₀ costs L₀ J₀ (chosen d l.2)
  visible : chosen m l.1 ∩ o.visible = J₀ ∩ o.visible
  paint : o.Lit (chosen m l.1) (fun i => Stock.columns n y ((layout τ).leg (i,false)) = true)
  active : ∃ (e : Fin n ↪ Fin n₀) (D : V₀ → Act F n₀) (J : Selection m)
      (C : Matrix (Fin n) (Fin n) F) (v : Fin n → Fin n → F),
    chosen m l.1 = J ∧
    Stored book e o.base D κ₀ ∧
    2 * cost costs J₀ = 2 * cost costs J + o.offset D ∧
    (∀ i, e ((layout τ).leg i) = (layout o.task).leg i) ∧
    Lineage o.base D ∧
    AtClock e o.base D c.virtual root (leafPrice n (c.strip y))
      (signs (Stock.columns n y)) (currentLengths n y) ∧
    Rates (layout τ) J costs L₀ (effective e c.virtual o.costs (leafPrice n (c.strip y))) ∧
    TableRep o K₀ J τ e D C ∧
    Phys.View C root (piles n y) (Wedge.home R) D₁.B v ∧
    Flip.Encodes panel.1 C (Stock.columns n y)

variable (wat : Watched o K₀ costs L₀ J₀ book κ₀ l τ₁ c y₀ root panel R₁)
include wat

theorem Watched.model : Model o K₀ costs L₀ J₀ book κ₀ l τ₁ c y₀ root panel R₁ := by
  obtain ⟨e,D,J,C,f,_,rest⟩ := wat.active
  exact ⟨wat.feasible,e,D,J,C,f,rest⟩

theorem Watched.window (names : Branched.Names (layout τ₁) b) :
    Stock.window m c b = o.visible := by
  obtain ⟨e,D,J,C,f,_,_,_,legs,_,clock,_⟩ := wat.active
  exact Atlas.window_eq legs clock names

theorem Watched.pins : (Stamp.pins root c.virtual).card ≤ Fintype.card V₀ := by
  obtain ⟨e,D,J,C,f,_,_,_,_,_,clock,_⟩ := wat.active
  have s : (Stamp.pins root c.virtual).image e ⊆ univ.image (fun g => (D g).pin) := by
    intro i h
    obtain ⟨j,v,rfl⟩ := mem_image.mp h
    obtain ⟨_,r,q⟩ := mem_filter.mp v
    obtain ⟨g,d⟩ := (clock.cut _).mp q
    exact mem_image.mpr ⟨g,mem_univ g,(clock.pin _ _ d).symm.trans (congrArg e r)⟩
  rw [← card_image_of_injective _ e.injective]
  exact (card_le_card s).trans (card_image_le.trans (le_of_eq card_univ))

end NR53.Branched.Rescan.Period
