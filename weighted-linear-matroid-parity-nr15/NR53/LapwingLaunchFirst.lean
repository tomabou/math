import NR53.LapwingCycleGate
import NR53.LapwingStageFloor
import NR53.GrebeFirstField
import NR53.InitLabPeriodResilientStart

/-! Abstract the potentially large table expressions before constructing the initial period state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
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
variable {rank span tick : ℕ} {ρ₀ : Fin n → ℕ} {prior₀ : Cabinet F}
  {ans : Answer} {lab : Mem ℕ}
open NR53.Branched.Rescan.Period.Bound

theorem Projection.at_start
    (src : Source K₀ costs (chosen m l.1) (chosen d l.2) τ₁ C₀ s₀ z₀)
    (ch : Branched.Chart K₀ costs (chosen m l.1) (chosen d l.2) L₀ z₀ R₁ pieces g₁ q₁ ι)
    (q : Verified (start z₀ 0) C₀ (Recording.label τ₁) s₀)
    (z : r₀ ≤ n) (size : (start z₀ 0).1.1.1.1.1.2 = r₀)
    (m₀ : Projection.Match n c (tables n r₀ D₀ H₀ (start z₀ 0)))
    (inv : Projection.Inverse (start z₀ 0) C₀ (Recording.label τ₁) r₀ D₀ H₀ f)
    (names : Names (layout τ₁) b)
    (h : WindowBounds n m rank t₀ D₀ 0 N opt)
    (cap : r₀ ≤ rank) :
    let x := start z₀ 0
    let y := trimmed n (tables n r₀ D₀ H₀ x) x
    let root := Bottom.readPin n y (Wedge.home R₁)
    let shade := Bottom.shadesAt (layout τ₁) c y (Wedge.home R₁)
    Stationed c b (ticket τ₁) D₀ t₀ H 0 N ρ₀ x y →
    Resilient n c H y →
    Stock.Stage R₁ y c shade b (Bottom.names y) root (Bottom.refresh (c.strip y) board)
      g₁ q₁ d l (fun i => q₁ (ι i)) opt H N t₀ →
    Bound.Live (a₁:=l) τ₁ y c b root board opt rank H N t₀ D₀ 0 ρ₀ x R₁
      g₁ q₁ (fun i => q₁ (ι i)) := by
  intro x y root shade st rs a
  exact ⟨h,size.le.trans cap,st,rs,a,Projection.exposed_pairs src ch q z m₀ inv,rfl,names⟩

end

/-! The current-state entrance initializes the complete live invariant, including its bounds for covered interior trees. -/
section
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover
open Phys Phys.Reader Phys.Bands.Level Tables Front Ordinary Packing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {d k N : ℕ} {δ : ℝ}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
  {T : Fin (width z) → Fin (width z) → F} {board : Flip.Board F}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)} {machine : Stock.Engine F k δ}
open Wedge.Spin Spin.Deferred Spin.Deferred.Ledger
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool
namespace Projection

set_option maxHeartbeats 310000 in
theorem Starting.live_input (b : Starting a z N A w τ C s) (q : Current a A w L z)
    (y : Room a z N) (h : 0 < a.2.1.1) (hi : (live a z).Nonempty)
    (c : Branched.Chart A w (selected a z) (live a z) L z.2.1.1 R P g μ ι)
    (v : Inverse (cabinet z) C (Recording.label τ) (height z) (a.2.1.1^2) (a.2.1.1^4) T)
    (e : Flip.Encodes board (exposed C (Recording.label τ) (entryTables a z) T)
      (rowBits (width z) (height z))) :
    let x := upper a z
    let root := Bottom.readPin (width z) x (Wedge.home R)
    Bound.Live (a₁:=z.1) τ x (entryStock a z) z.2.1.2.2 root (board,z.2.1.2.1.2)
      (params a) (a.2.1.1^12) (smallLimit a) N (limit a) (a.2.1.1^2) 0
      (firstLabel (width z) (a.2.1.1^2) (cabinet z)) (cabinet z) R g μ (fun j => μ (ι j)) := by
  intro x root
  have st := (b.stage q y h hi c v e).1
  have main := y.main
  have room := y.span
  have k := (Nat.pow_le_pow_right h (by decide : 2 ≤ 12)).trans y.scale
  have mass := q.rows
  have sz := sizes q
  have j : Bound.WindowBounds (width z) a.1.2 (a.2.1.1^12) (limit a)
      (a.2.1.1^2) 0 N (params a) :=
    ⟨Nat.zero_lt_succ _,le_rfl,by omega,by omega,by unfold limit;omega,y.scale,le_rfl⟩
  have g₁ : height z ≤ a.2.1.1^12 := by omega
  have r := b.check.resilient (r₀:=height z) rfl sz (a.2.1.1^2) (a.2.1.1^4)
    (limit a) a.1.2 z.2.1.2.2 z.2.2
  have base := Projection.at_start (l:=z.1) (board:=(board,z.2.1.2.1.2))
    b.source c b.check sz rfl
    (create_match (width z) a.1.2 (limit a) (cabinet z) (entryTables a z) z.2.1.2.2 z.2.2)
    v b.names j g₁ (b.init.stationed b.check sz) r st
  exact base

end Projection
end

end NR53.Branched.Rescan.Period
