import NR53.LapwingStageFloor
import NR53.TieLabStockTransfer
import NR53.LapwingRequestSeed
import NR53.InitLabPeriodRenewLive
import NR53.InitLabPeriodCarriedSource
import NR53.InitLabPeriodMotionDepth
import NR53.WagtailMoveLengths

/-! Isolating the singleton coordinates leaves the size of each virtual block unchanged. -/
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
open NR53.Interval
variable {k₀ : ℕ} {e₀ : ↥(chosen d l.2) → Fin n} {v : Recovery.Extract.Readout F}
  {task : NR53.Interval.Request F} {machine : Stock.Engine F k₀ δ} {panel : Tableau F}

theorem Stock.Traceable.big
    (q : Stock.Traceable R₁ T₁ y₀ c t₁ b u₀ root panel)
    (v₀ : c.Present y₀ R₁ (Stock.columns n y₀) t₀ m N)
    (j₁ : Stock.Multiple δ p₁ H N t₀ c y₀ t₁ (Stock.columns n y₀) R₁ T₁ Q₁)
    (h : ∀ i, c.virtual i.val = true ↔ i ∈ X.hidden) :
    Wave.LargeBlocks X (isolate (Stock.scope R₁ T₁) root) := by
  obtain ⟨_,_,t,_⟩ := q.matrix
  intro i e
  have p := (h i).mpr e
  have m : i ∈ Stock.scope R₁ T₁ := Classical.byContradiction fun v => q.outside i v p
  have d := Stock.view_closed (S₀:=T₁) t q.fixed
  have eq : {k | isolate (Stock.scope R₁ T₁) root k = isolate (Stock.scope R₁ T₁) root i} =
      part root (root i) := by
    ext k
    change isolate _ _ k = isolate _ _ i ↔ root k = root i
    rw [show isolate (Stock.scope R₁ T₁) root i = root i from ite_eq_left m]
    refine ⟨fun g => isolate_preimage ((d i).mp m) g,fun g => ?_⟩
    have a : k ∈ Stock.scope R₁ T₁ := (d k).mpr (g.symm ▸ (d i).mp m)
    rw [isolate,ite_eq_left a,g]
  rw [eq]
  exact q.large v₀ j₁ i p

/-! The finite masks preserve the requesting predicate even though its types depend on the width field of the paid output. -/
theorem Stock.Agrees.request {v' : Recovery.Extract.Readout F}
    (a : Stock.Agrees m n d v v') (y : Wave F)
    {X : Upper (Fin y.width)} {g ρ : Fin y.width → Fin y.width}
    {π p : Fin y.width → ℤ} {s : Fin y.width → Bool}
    {P : FamilyOut F (Fin y.width)}
    {A₀ : Ext F (Fin y.width → F) ≃ₗ[F] Ext F (Fin y.width → F)}
    {D : Form F (Fin y.width → F)} {u : ↥(chosen d l.2) → Fin y.width}
    (sz : y.width = n)
    (h : Wave.Requesting (y.attach m d b l v) false X g ρ π p s P A₀ D
       (Wave.chosenSet y m b v) (removed u (chosen d v.2.2))) :
    Wave.Requesting (y.attach m d b l v') false X g ρ π p s P A₀ D
      (Wave.chosenSet y m b v') (removed u (chosen d v'.2.2)) := by
  unfold Wave.attach Wave.chosenSet
  rw [a.rows,a.names (j:=m+y.width) (by rw [sz]),
    a.live (d:=Mark.route m y.width b y.owner) (by change m+y.width = m+n;rw [sz]),
    a.units]
  exact h

/-! Carry the precise costs in the live stack through the actual paid normalization and truncation. -/
section
variable {rank span tick : ℕ} {ρ₀ : Fin n → ℕ} {prior₀ : Cabinet F}
  {ans : Answer} {lab : Mem ℕ}
open NR53.Branched.Rescan.Period.Bound

set_option maxHeartbeats 1200000 in
theorem Bound.Live.carried [NeZero n]
    (act : Bound.Live (a₁:=l) τ₁ y₀ c b root board opt rank H N t₀ span tick ρ₀ prior₀
      R₁ g₁ q₁ e₀)
    (sv : Stock.Served R₁ y₀ c (Mark.color (layout τ₁) root {i | c.virtual i.val = true}
      (leafPrice n (c.strip y₀))) b (Bottom.names y₀) root (Bottom.refresh (c.strip y₀) board)
      g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v) :
    let x := Stock.actual n m d c y₀ (Bottom.refresh (c.strip y₀) board) b (Bottom.names y₀) l v
    Carried c.virtual (Stock.columns n y₀) H span tick (currentLengths n y₀) x.job.1 := by
  have a := act.stage
  have q := a.image
  obtain ⟨parts,w⟩ := q.branches
  obtain ⟨_,_,cfg⟩ := q.casting
  obtain ⟨_,_,view,_⟩ := q.matrix
  have p := sv.multiple.staged w a.display cfg view q.pins q.outside q.still
  have u := carried_source p w act.station act.resilient (read_lengths n c y₀)
  obtain ⟨_,_,_,_,_,tr,_⟩ := q.launch a.display sv.multiple a.request.saved a.request.away sv.solved
  exact (u.normalized tr).bounded

/-! Use the billed virtual length at the isolated root. Gate conditions depend only on the outer prices. -/
theorem Bound.Live.lengths_at
    (act : Bound.Live (a₁:=l) τ₁ y₀ c b root board opt rank H N t₀ span tick ρ₀ prior₀
      R₁ g₁ q₁ e₀)
    (hid : ∀ i, i ∈ X.hidden ↔ c.virtual i.val = true) :
    Wave.Lengths X (isolate (Stock.scope R₁ (others R₁ g₁)) root) (currentLengths n y₀) := by
  intro i e
  have p := (hid i).mp e
  have m : i ∈ Stock.scope R₁ (others R₁ g₁) :=
    Classical.byContradiction fun v => act.stage.image.outside i v p
  rw [isolate,ite_eq_left m]
  exact act.lengths i p

theorem Bound.GateFacts.with_prices {A : Form F (Fin n → F)}
    (g : Bound.GateFacts τ π p γ A)
    (o : ∀ i ∉ Restart.realm τ, p i = π' i) : Bound.GateFacts τ π' p γ A :=
  ⟨g.silent,o,g.quiet,g.even,g.light,g.uniform⟩

end

end NR53.Branched.Rescan.Period
