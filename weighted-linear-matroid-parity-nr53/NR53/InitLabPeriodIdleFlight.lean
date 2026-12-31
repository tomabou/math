import NR53.InitLabPeriodIdleSupport
import NR53.InitLabPeriodIdleDock

/-! The terminal case of the same search supplies a boundary and a valid reversal with unchanged observed data. -/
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

set_option maxHeartbeats 2400000 in
theorem Bound.Live.boundary [NeZero n] (Vw : Selection m → (V₀ → Fin n₀) → Prop)
    (act : Bound.Live (a₁:=l) τ₁ y₀ c b root board opt rank H N t₀ span tick ρ₀ prior₀
      R₁ g₁ q₁ e₀)
    (sv : Stock.Served R₁ y₀ c (Mark.color (layout τ₁) root {i | c.virtual i.val = true}
      (leafPrice n (c.strip y₀))) b (Bottom.names y₀) root (Bottom.refresh (c.strip y₀) board)
      g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v)
    (stall : ¬(chosen d v.2.2).card < (chosen d l.2).card)
    (view₀ : Vw J₁ (fun v => (U₁ v).pin))
    (names : ∀ j : ↥(chosen d l.2), head (τ₁.fst (.inr j)).val = (τ₁.snd (.inr j)).val)
    (units : ∀ j, e₀ j = Restart.Units τ₁ j)
    (gate : Bound.GateFacts τ₁ (leafPrice n (c.strip y₀)) (Stock.axisPrice n y₀)
       (Stock.columns n y₀) (matrixForm D₁.form))
    (data : Stored book ι₀ o.base U₁ κ₀)
    (ref : 2 * cost costs J₀ = 2 * cost costs J₁ + o.offset U₁)
    (feas : Feasible K₀ costs L₀ J₀ (chosen d l.2))
    (snd : o.Sound K₀ costs L₀ J₁ τ₁ ι₀ U₁ X μ root π (Stock.axisPrice n y₀)
      (signs (Stock.columns n y₀)) P A₀ (matrixForm D₁.form))
    (large : Wave.LargeBlocks X μ) (hid : ∀ i, i ∈ X.hidden ↔ c.virtual i.val = true)
    (time : Timed X (currentLengths n y₀))
    (eq : μ = isolate (Stock.scope R₁ (others R₁ g₁)) root) :
    let x := Stock.actual n m d c y₀ (Bottom.refresh (c.strip y₀) board) b (Bottom.names y₀) l v
    Wave.Stock x (Stock.columns n y₀) (Uncut.thin (c.strip y₀)).2
      (Roll.depth (Roll.layer (c.strip y₀))) rank N →
    Wave.Requesting x false X μ root π (Stock.axisPrice n y₀)
      (Stock.columns n y₀) P A₀ (matrixForm D₁.form) Δ (removed e₀ (chosen d v.2.2)) →
    (Stock.cargo opt.1 n m d (Stock.noBook c) y₀ (Bottom.refresh (c.strip y₀) board)
      b (Bottom.names y₀) l v).Sound rank H t₀ N ∧
    Ledger.Boundary o K₀ costs L₀ J₀ book κ₀ x (chosen d l.2) v.2 b head
      (currentLengths n y₀) (Uncut.thin (c.strip y₀)).2 (Roll.depth (Roll.layer (c.strip y₀)))
      rank H t₀ span tick N opt Vw := by
  intro x supply ask
  have emp : Δ = ∅ := by
    ext i
    refine (ask.ready.picks i).symm.trans ?_
    have g := Mark.axes (m:=m) (Mark.route m n b (Bottom.names y₀)) v.1.2.2.2 i
    rw [sv.idle_labels stall le_rfl, chosen_nil] at g
    exact g
  subst Δ
  have partners : Refill.Partners X.zone := by
    rw [snd.names.zone]
    exact Ledger.realm_partners (x:=x) τ₁
  refine ⟨sv.idle_physical act.back stall supply partners ask,?_⟩
  rw [show e₀ = Restart.Units τ₁ from funext units] at ask
  have lens := act.lengths_at hid
  rw [← eq] at lens
  have gates := gate.with_prices (π':=π) (fun i e => snd.outside i (by rwa [snd.names.zone]))
  exact ⟨sv.idle_rows stall,feas,act.window,τ₁,ι₀,U₁,J₁,X,μ,root,π,Stock.axisPrice n y₀,
    Stock.columns n y₀,P,A₀,matrixForm D₁.form,view₀,act.keys,names,data,ref,snd,ask,gates,
    large,lens,time,supply,row_cap act.stage.request,c.virtual,act.carried sv,fun _ h => h⟩

end NR53.Branched.Rescan.Period
