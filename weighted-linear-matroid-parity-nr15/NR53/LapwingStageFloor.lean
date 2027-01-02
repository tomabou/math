import NR53.LapwingTrimTotal
import NR53.InitLabPeriodStack
import NR53.LapwingSitesCut
import NR53.GrebePriceCuts
import NR53.MerlinCastActual
import NR53.LapwingStageGates

/-! The sum invariant specializes to the stack actually stored in the cabinet. -/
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

section
open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {K₀ : Mat F d m} {b : Addr} {u₀ : Mem ℕ} {shape : Fin n → Spin.Structure (Fin n)}
  {span₀ : Fin n → ℕ} {y₀ : Cabinet F}

theorem Screen.sums [NeZero n]
    (r : Screen w c a (leafPrice n y₀) p s L A C D (Roll.layer y₀) X P A₀)
    (e : Boundary w c μ L) (odd : ∀ i, s i % 2 = 1) :
    let price := rawFee n (Observed.stack n y₀).2.2
    (∀ i j, μ i = j → μ j = i → price i + price j = leafPrice n y₀ i + leafPrice n y₀ j) ∧
    (∀ i ∉ L, price i = leafPrice n y₀ i) := by
  rw [Observed.stack,Actual.Gauge.fresh,show Actual.record (Uncut.thin y₀) = extract (Roll.layer y₀)
    from strip_extract (Roll.layer y₀)]
  exact r.totals e odd (fun i => (pad_axis _ _ i).symm)

end

/-! The height, shape, price and virtual bit carried by the physical reader all refer to the same archived cell. -/
theorem place_cells {shape : Fin n → Spin.Structure (Fin n)} {span : Fin n → ℕ}
    (v : Anchored B₀ x₀ r₀ D₀ H₀ depth) (q : Verified x₀ C₀ root s₀) (z : r₀ ≤ n)
    (m₀ : Projection.Match n c (tables n r₀ D₀ H₀ x₀))
    (y : Projection.Decorated x₀ r₀ D₀ H₀ shape span)
    (a : Fin n → Fin n) (b : Addr) (u₀ : Mem ℕ) :
    let x₁ := trimmed n (tables n r₀ D₀ H₀ x₀) x₀
    PlacedCells B₀ x₀ depth (Mark.mixed m b u₀ (Bottom.readPin n x₁ a) shape span)
      c (leafPrice n (c.strip x₁)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    rw [m₀.flags,v.members q z]
  · intro g i p
    rw [v.region] at p
    exact Projection.named q z (v.cuts g) p a
  · intro g
    exact (y (v.cuts g) _ (v.cuts g).1.held).1.trans (v.region g).symm
  · intro g
    exact (y (v.cuts g) _ (v.cuts g).1.held).2
  intro g i p
  rw [v.region] at p
  exact m₀.covered q z (v.cuts g) p

/-! Take the tags, cut durations and lower ledger from one decoration of the actual projected screen. -/
section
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

set_option maxHeartbeats 1600000 in
theorem Projection.floor_files {panel : Tableau F}
    (src : Source K₀ costs (chosen m l.1) (chosen d l.2) τ₁ C₀ s₀ z₀)
    (ch : Branched.Chart K₀ costs (chosen m l.1) (chosen d l.2) L₀ z₀ R₁ pieces g₁ q₁ ι)
    (r : Ledger.Recipe B₀ (start z₀ 0) C₀ (Recording.label τ₁) s₀ r₀ m D₀ H₀ stack depth
      (Branched.ticket τ₁) R₀ ν P₀)
    (size : (start z₀ 0).1.1.1.1.1.2 = r₀) (h : 0 < H₀)
    (m₀ : Projection.Match n c (tables n r₀ D₀ H₀ (start z₀ 0)))
    (sync : InSync (layout τ₁) C₀ s₀ board)
    (inv : Projection.Inverse (start z₀ 0) C₀ (Recording.label τ₁) r₀ D₀ H₀ f)
    (names : Names (layout τ₁) b)
    (tr : Stock.Traceable R₁ (others R₁ g₁)
      (trimmed n (tables n r₀ D₀ H₀ (start z₀ 0)) (start z₀ 0)) c t₁ b u₀
      (Bottom.readPin n (trimmed n (tables n r₀ D₀ H₀ (start z₀ 0)) (start z₀ 0))
        (Wedge.home R₁)) panel)
    (zone : Stock.scope R₁ (others R₁ g₁) = Restart.realm τ₁) :
    let x := start z₀ 0
    let y := trimmed n (tables n r₀ D₀ H₀ x) x
    let root := Bottom.readPin n y (Wedge.home R₁)
    let shade := Bottom.shadesAt (layout τ₁) c y (Wedge.home R₁)
    Nonempty (LowerFiles τ₁ B₀ P₀ x C₀ depth) ∧
    PairedRoots τ₁ c root ∧
    (∃ g, Phys.View (Projection.exposed C₀ (Recording.label τ₁) (tables n r₀ D₀ H₀ x) f)
       root (piles n y) (Wedge.home R₁) D₁.B g) ∧
    ∃ shape span, Casts (Mark.mixed m b u₀ root shape span) c shade
       (leafPrice n (c.strip y)) (Front.paint n y.1.1) ∧
      PlacedCells B₀ x depth (Mark.mixed m b u₀ root shape span) c (leafPrice n (c.strip y)) := by
  have q := r.verified
  have z := r.rows
  obtain ⟨g,w⟩ := (src.raw ch).visible
  have keys := (Phys.printed ch.stack.root.data).1
  have color := src.filed.trace.paint
  obtain ⟨sh,sp,dec,_⟩ := Projection.decorate q z D₀ H₀
  have cut := Projection.cuts q z color size h m₀ (Projection.paired src ch)
    (Projection.label_fixed τ₁) inv keys w dec
  have arm := place_cells (m:=m) r.anchors q z m₀ dec (Wedge.home R₁) b u₀
  have inside (i : Fin n) (a : c.virtual i.val = true) : i ∈ Stock.scope R₁ (others R₁ g₁) :=
    Classical.byContradiction fun x => tr.outside i x a
  refine ⟨old_files r sync.pair ?_,Projection.paired_roots q z m₀ inv keys w,
    ⟨_,Bottom.view (Projection.forest q z (Projection.label_fixed τ₁) inv keys w)⟩,sh,sp,?_,arm⟩
  · intro g i y
    rw [← zone]
    exact inside i ((arm.flag i).mpr ⟨g,y⟩)
  exact cut.scoped (Projection.ordinary src q z m₀ sync) names tr.owners
    (fun _ => Iff.rfl) inside

end

end NR53.Branched.Rescan.Period
