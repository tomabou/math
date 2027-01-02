import NR53.LapwingWatchIssue
import NR53.LapwingArchiveClose
import NR53.LapwingFlightValid
import NR53.InitLabPeriodTurnFinal
import NR53.TieLabStockStepSignals
import NR53.TieLabStockTrimPay
import NR53.InitLabPeriodReverseServed
import NR53.TieLabStockScreenRate

/-! Connect a physical kit to its runtime settings. The marked and screened bits are the actual compared inputs. -/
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
variable {rank span tick : ℕ} {ρ₀ : Fin n → ℕ} {prior₀ : Cabinet F}
  {ans : Answer} {lab : Mem ℕ}
open NR53.Branched.Rescan.Period.Bound
variable {n₀ κ₀ : ℕ} {book : Ledger.Log F}
    {o : Ledger.Atlas F V₀ n₀ d m}
    {ι₀ : Fin n ↪ Fin n₀} {U₁ : V₀ → Act F n₀}
    {J₁ : Selection m} {Δ : Set (Fin n)} {head : Mem ℕ}
variable {img : Matrix (Fin n) (Fin n) F}
open scoped symmDiff
open Restitch 
variable {a₀ : Kit F} {marks ids : Mem Bool} {N₀ K₁ : ℕ}
  {Z E₀ V₁ J₂ : Selection m} {σ₁ : Stock.Ticket}

def Bound.Kit.call (a : Kit F) (d m : ℕ) (l : Answer) (opt : ℕ × ℕ × Bool)
    (marks ids : Mem Bool) (t₀ : ℕ) (book : Ledger.Log F) : Turn F :=
  (a,((d,m),(opt.1,opt.2.1),marks,ids),(t₀,d,l,opt),book)

def Bound.Kit.loadout (a : Kit F) (n m d : ℕ) (l : Answer) (opt : ℕ × ℕ × Bool)
    (v : Recovery.Extract.Readout F) :=
  Stock.cargo opt.1 n m d (Stock.noBook a.stock) a.sheet
    (Bottom.refresh (a.stock.strip a.sheet) a.table) a.addr (Bottom.names a.sheet) l v

def Bound.Kit.bundle (a : Kit F) (n d m : ℕ) (l : Answer) (opt : ℕ × ℕ × Bool)
    (marks ids : Mem Bool) (t₀ : ℕ) (book : Ledger.Log F) (machine : Stock.Engine F k₀ δ)
    (v : Recovery.Extract.Readout F) : Reversal F :=
  let z := a.call d m l opt marks ids t₀ book
  (((a.loadout n m d l opt v,v.2,machine.distance z.launch),z.charges machine),z.kit,book,t₀)

structure FrameBounds (o : Ledger.Atlas F V₀ n₀ d m) (δ : ℝ)
    (k₀ H t₀ N N₀ K₁ κ₀ : ℕ) (opt : ℕ × ℕ × Bool) : Prop where
  positive : 0 < opt.1
  cap : opt.1^12 ≤ N
  depth : 4*(H+2)+5+t₀ ≤ 10000*opt.1^4
  rows : d ≤ N
  ambient : n₀ ≤ N
  count : κ₀ ≤ 64*opt.1^12
  pins : Fintype.card V₀ ≤ opt.1^8
  space : 200*N ≤ N₀
  two : 2 ≤ K₁
  depth' : t₀+1 ≤ K₁*opt.1^2
  threshold : H ≤ K₁*opt.1^8
  fee : 2*constantFor δ ≤ K₁
  large : 12*k₀ ≤ K₁
  kp : 32 ≤ k₀
  de : 0 < δ
  ordinary : opt.2.2 = false

/-! The order used for the actual reversal is the same order constructed from the certified size and the returned mask. -/
theorem Bound.Kit.bundle_eq (marks ids : Mem Bool) (book : Ledger.Log F)
    (act : Bound.Live (a₁:=l) τ₁ a₀.sheet a₀.stock a₀.addr root a₀.table opt rank H N
      t₀ (opt.1^2) a₀.tick ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (machine : Stock.Engine F k₀ δ) :
    let z := a₀.call d m l opt marks ids t₀ book
    z.reversal machine = a₀.bundle n d m l opt marks ids t₀ book machine
      (machine.report z.launch) := by
  intro z
  exact congrArg (fun p => (((p,(machine.report z.launch).2,machine.distance z.launch),
    z.charges machine),z.kit,book,t₀)) (act.stage.delivery_eq machine)

theorem FrameBounds.limits (q : FrameBounds o δ k₀ H t₀ N N₀ K₁ κ₀ opt)
    (x : WindowBounds n m rank t₀ span tick N opt) :
    Stock.Limits δ K₁ opt.1 n N N₀ t₀ H d := by
  have := x.room
  have := q.space
  have := q.rows
  exact ⟨q.two,by omega,by omega,by omega,q.depth',q.threshold,q.fee⟩

/-! One physical reversal returns a completed feasible basis sharing the solver's visible mask, or preserves the exact incoming basis. -/
set_option maxHeartbeats 2400000 in
theorem Watched.capture [NeZero n] (marks ids : Mem Bool)
    (mo : Watched o K₀ costs L₀ J₀ book κ₀ l τ₁ a₀.stock a₀.sheet root a₀.table R₁)
    (act : Bound.Live (a₁:=l) τ₁ a₀.sheet a₀.stock a₀.addr root a₀.table opt rank H N
      t₀ (opt.1^2) a₀.tick ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ a₀.sheet a₀.stock root R₁ g₁ q₁ e₀)
    (sv : Stock.Served R₁ a₀.sheet a₀.stock (Mark.color (layout τ₁) root
      {i | a₀.stock.virtual i.val = true} (leafPrice n (a₀.stock.strip a₀.sheet)))
      a₀.addr (Bottom.names a₀.sheet) root (Bottom.refresh (a₀.stock.strip a₀.sheet) a₀.table)
      g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v)
    (q : FrameBounds o δ k₀ H t₀ N N₀ K₁ κ₀ opt) :
    let j := a₀.bundle n d m l opt marks ids t₀ book machine v
    Stock.Reflects (l:=l) R₁ a₀.sheet g₁ e₀ K₀ costs L₀ J₀ ∧
    j.Valid rank H N ∧
    ∃ J₂, Tight K₀ costs L₀ J₀ (chosen d l.2) J₂ (chosen d v.2.2) ∧
      (¬(chosen d v.2.2).card < (chosen d l.2).card → J₂ = J₀) ∧
      Ledger.Archived o K₀ costs L₀ J₂ j.book.run (κ₀+1) v.2 j.next rank H N opt := by
  intro j
  obtain ⟨refl₀,flight,still⟩ := mo.issue act info sv
  have good : j.cargo.Sound rank H t₀ N := by
    by_cases s : (chosen d v.2.2).card < (chosen d l.2).card
    · exact sv.physical act.back s
    exact (still s).1
  have valid := Ledger.reversal_valid (j:=j) (o₀:=o) flight.flight good rfl
    q.cap q.depth q.rows q.ambient q.count
  refine ⟨refl₀,valid.1,flight.close ?_⟩
  intro s
  exact ⟨by rw [sv.idle_pairs s]; exact mo.visible,(still s).2⟩

end NR53.Branched.Rescan.Period
