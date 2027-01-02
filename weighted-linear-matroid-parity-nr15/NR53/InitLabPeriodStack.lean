import NR53.InitLabPeriodStaged
import NR53.RibbonSource
import NR53.RapidSource
import NR53.InitLabPeriodThinReplay
import NR53.TieLabObserveQuota

/-! Clipping preserves all premises for the fast sparse postorder extractor. -/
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

section
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
namespace Physical

theorem unused (r : Physical w c a s p L Q t₁ C D f x₀) (i) (h : i ∉ L) :
    (piles n (c.strip x₀) i).2.1 = 0 := by
  rw [Stock.strip_real r.width (r.outside _ h)]
  exact r.still _ h

theorem rapid (r : Physical w c a s p L Q t₁ C D f x₀)
    (q : Roll.Shows (Roll.layer (c.strip x₀)) s p (piles n (c.strip x₀)) a)
    (t : ∀ i, Pile.Sums i.val (piles n x₀ i)) :
    Collect.Rapid.Good n (Roll.layer (c.strip x₀)) :=
  live_shelves (T:=fun i => Recover.forget (Q i)) r.view
    (Stock.strip_depth r.width r.depth) r.alive r.unused q
    (fun _k h => (r.sketch h).shelf r.cast.real) (Stock.strip_sums r.width t)

end Physical
end

/-! The normalized response and the physical projection refer to the same stack of saved intervals. -/
section
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}
open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
   {α₀ : ℕ} {r : Fin n → Bool}

theorem Screen.project [NeZero n]
    (r : Screen w c a (leafPrice n x₀) p s L A C D (Roll.layer x₀) X P A₀)
    (par : Parallel P (Recover.forget A)) (e : Boundary w c μ L)
    (odd : ∀ i, s i % 2 = 1) :
    ∃ Y Q A₁, Shorn w c a μ (leafPrice n x₀) p s L A C D (Roll.layer x₀)
      (Observed.stack n x₀) Y Q A₁ ∧ Parallel Q (Recover.forget A) := by
  rw [Observed.stack,Actual.Gauge.fresh,show Actual.record (Uncut.thin x₀) = extract (Roll.layer x₀)
    from strip_extract (Roll.layer x₀)]
  exact r.normalize par e odd (fun i => (pad_axis _ _ i).symm)

end

end NR53.Branched.Rescan.Period
