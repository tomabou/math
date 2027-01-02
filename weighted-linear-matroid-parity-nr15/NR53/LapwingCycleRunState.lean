import NR53.LapwingCallCapture
import NR53.GrebeReportRelate
import NR53.LapwingRecordRows
import NR53.TieLabRadiusWatch
import NR53.InitLabPeriodStrideWatch
import NR53.InitLabPeriodStrideRearmed

/-! Derive the real comparison bound from the atlas and the permitted private pairs at a middle-band call. -/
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

theorem Watched.screen
    (mo : Watched o K₀ costs L₀ J₀ book κ₀ l τ₁ a₀.stock a₀.sheet root a₀.table R₁)
    (act : Bound.Live (a₁:=l) τ₁ a₀.sheet a₀.stock a₀.addr root a₀.table opt rank H N
      t₀ (opt.1^2) a₀.tick ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (q : FrameBounds o δ k₀ H t₀ N N₀ K₁ κ₀ opt)
    (ctl : Controlled K₀ V₁) (cover : ∀ j, j ∈ E₀ ∨ j ∈ V₁)
    (out : chosen m v.2.1 ∩ o.visible = J₂ ∩ o.visible) :
    Stock.Screen a₀.stock a₀.addr root K₀ l v.2 opt.1 (E₀ ∩ o.visible) J₀ J₂ := by
  have z := mo.window act.keys
  exact ⟨mo.feasible.basis,by rw [z]; exact mo.visible,by rw [z]; exact out,
    mo.pins.trans q.pins,E₀,V₁,by rw [z],cover,ctl⟩

/-! Use the same search step and the same screen to pay for solving and for the complete possible reversal. -/
set_option maxHeartbeats 1000000 in
theorem Watched.rated
    (mo : Watched o K₀ costs L₀ J₀ book κ₀ l τ₁ a₀.stock a₀.sheet root a₀.table R₁)
    (act : Bound.Live (a₁:=l) τ₁ a₀.sheet a₀.stock a₀.addr root a₀.table opt rank H N
      t₀ (opt.1^2) a₀.tick ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (sv : Stock.Served R₁ a₀.sheet a₀.stock (Mark.color (layout τ₁) root
      {i | a₀.stock.virtual i.val = true} (leafPrice n (a₀.stock.strip a₀.sheet)))
      a₀.addr (Bottom.names a₀.sheet) root (Bottom.refresh (a₀.stock.strip a₀.sheet) a₀.table)
      g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v)
    (q : FrameBounds o δ k₀ H t₀ N N₀ K₁ κ₀ opt)
    (ctl : Controlled K₀ V₁) (cover : ∀ j, j ∈ E₀ ∨ j ∈ V₁)
    (out : chosen m v.2.1 ∩ o.visible = J₂ ∩ o.visible)
    (lib : Stock.Library opt.1 N₀ a₀.stock a₀.saved)
    (report : Stock.SearchStep k₀ opt.1 opt.2.1 K₀ costs L₀ Z (E₀ ∩ o.visible) J₀
      (chosen d l.2) J₂ (chosen d v.2.2)
      (Packing.dispatch (Stock.order (Stock.start a₀.stock a₀.sheet t₀ d l a₀.addr.2.2 opt))) σ₁) :
    let w := Stock.start a₀.stock a₀.sheet t₀ d l a₀.addr.2.2 opt
    Stock.Rated machine w a₀.saved K₁ N₀ (Stock.surcharge σ₁) ∧
      Reversal.Priced k₀ (Stock.surcharge σ₁) opt.1 (a₀.loadout n m d l opt v).short
        (Packing.dispatch (Stock.order w)) := by
  intro w
  have scr := mo.screen act q ctl cover out
  refine ⟨sv.logged_rate report (fun _ _ => scr) (q.limits act.window) q.de q.kp q.large lib,?_⟩
  by_cases h : (chosen d v.2.2).card < (chosen d l.2).card
  · exact sv.reverse_price report (fun _ _ => scr) h
  exact sv.idle_price h _

/-! One report matches the chosen tight step, comparison bits, actual reversal, and charged search. -/
structure CertifiedCall (o : Ledger.Atlas F V₀ n₀ d m) (K₀ : Mat F d m) (costs : Fin m → ℤ)
    (L₀ : Prices d h) (J₀ : Selection m) (κ₀ : ℕ) (l : Answer)
    (Z E₀ : Selection m) (opt : ℕ × ℕ × Bool) (z : Turn F) (machine : Stock.Engine F k₀ δ)
    (K₁ N₀ N rank H : ℕ) (J₂ : Selection m) : Prop where
  step : Stock.SearchStep k₀ opt.1 opt.2.1 K₀ costs L₀ Z (E₀ ∩ o.visible) J₀ (chosen d l.2)
    J₂ (chosen d (z.reversal machine).answer.2) z.request (z.charges machine)
  stored : Ledger.Archived o K₀ costs L₀ J₂ (z.reversal machine).book.run (κ₀+1)
    (z.reversal machine).answer (z.reversal machine).next rank H N opt
  stopped : z.drop machine = false → Exhausted K₀ costs L₀ J₀ (chosen d l.2)
  rows : (z.reversal machine).rows = d
  pairs : (z.reversal machine).pairs = m
  scale : (z.reversal machine).scale = opt.1
  height : 5 * (z.reversal machine).next.source.rows ≤ opt.1^12
  search : Turn.Rated machine z K₁ N₀ (Stock.surcharge (z.charges machine))
  space : 200*N ≤ N₀
  valid : Reversal.Valid (z.reversal machine) rank H N
  price : Reversal.Priced k₀ (Stock.surcharge (z.charges machine)) z.scale
    (z.reversal machine).cargo.short z.request

/-! Construct the step from the deterministic search. All branches refer to that same physical request and ledger. -/
set_option maxHeartbeats 2800000 in
theorem Watched.certify [NeZero n]
    (mo : Watched o K₀ costs L₀ J₀ book κ₀ l τ₁ a₀.stock a₀.sheet root a₀.table R₁)
    (act : Bound.Live (a₁:=l) τ₁ a₀.sheet a₀.stock a₀.addr root a₀.table opt rank H N
      t₀ (opt.1^2) a₀.tick ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ a₀.sheet a₀.stock root R₁ g₁ q₁ e₀)
    (q : FrameBounds o δ k₀ H t₀ N N₀ K₁ κ₀ opt)
    (ctl : Controlled K₀ V₁) (cover : ∀ j, j ∈ E₀ ∨ j ∈ V₁)
    (lib : Stock.Library opt.1 N₀ a₀.stock a₀.saved)
    (zv : chosen m marks = Z) (iv : chosen m ids = E₀ ∩ o.visible)
    (cap : (chosen d l.2).card ≤ opt.2.1)
    (near : opt.1^5 ≤ opt.2.1 → mismatch J₀ Z (E₀ ∩ o.visible) < opt.1^8)
    (sub : SubtreeEstimate δ) (machine : Stock.Engine F k₀ δ) :
    let z := a₀.call d m l opt marks ids t₀ book
    ∃ J₂, CertifiedCall o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z machine K₁ N₀ N rank H J₂ := by
  intro z
  obtain ⟨Q,sv⟩ := act.stage.serve (by have := q.kp; omega : 0 < k₀) q.de sub machine
  have rad := fun (_ : opt.1^5 ≤ opt.2.1) => mo.radius act info sv cover ctl q.pins
  let ans := machine.report z.launch
  have k : z.reversal machine = a₀.bundle n d m l opt marks ids t₀ book machine ans :=
    Kit.bundle_eq marks ids book act machine
  obtain ⟨ref,valid,J₂,out,idle,r⟩ := mo.capture marks ids act info sv q
  have bits : (chosen d ans.2.2).card < (chosen d l.2).card →
      chosen m ans.2.1 ∩ (E₀ ∩ o.visible) = J₂ ∩ (E₀ ∩ o.visible) := by
    intro _
    have a : chosen m ans.2.1 ∩ o.visible = J₂ ∩ o.visible := r.visible
    rw [inter_comm E₀,← inter_assoc,a,inter_assoc]
  have t : Stock.SearchStep k₀ opt.1 opt.2.1 K₀ costs L₀ Z (E₀ ∩ o.visible)
      J₀ (chosen d l.2) J₂ (chosen d ans.2.2) z.request (z.charges machine) :=
    sv.logged q.ordinary ref cap near rad out idle bits zv iv
  obtain ⟨rated,price⟩ := mo.rated act sv q ctl cover r.visible lib t
  have size := act.window.tags
  have room := act.window.room
  have := q.rows
  have := q.space
  refine ⟨J₂,t,?_,?_,by rw [k]; rfl,by rw [k]; rfl,by rw [k]; rfl,?_,⟨rated,q.positive,by omega,?_,?_⟩,q.space,?_,?_⟩
  · rw [k]
    exact r
  · intro still
    exact (sv.no_move ref mo.feasible (fun h =>
      Bool.false_ne_true (still.symm.trans ((z.drop_iff machine).mpr h)))).2
  · rw [k]
    exact (mo.issue act info sv).2.1.flight.height
  · change d ≤ N₀
    omega
  · change m ≤ N₀
    omega
  · rw [k]
    exact valid
  rw [k]
  exact price

/-! At a call boundary the mathematical data describe the same runtime kit as the precharged search library. -/
section
variable {kit₀ : Kit F} {z₁ : Turn F} {w₁ : ℕ}
variable {path : ℕ → Prices d h}

structure Operating (o : Ledger.Atlas F V₀ n₀ d m) (K₀ : Mat F d m) (costs : Fin m → ℤ)
    (L₀ : Prices d h) (J₀ : Selection m) (κ₀ : ℕ) (l : Answer)
    (Z E₀ : Selection m) (opt : ℕ × ℕ × Bool) (z : Turn F)
    (δ : ℝ) (k₀ K₁ N₀ N rank H : ℕ) : Prop where
  settings : z.settings.1 = (d,m) ∧ z.settings.2.1 = (opt.1,opt.2.1)
  params : z.params.2 = (d,l,opt)
  marked : chosen m z.settings.2.2.1 = Z
  screen : chosen m z.settings.2.2.2 = E₀ ∩ o.visible
  bounds : FrameBounds o δ k₀ H z.params.1 N N₀ K₁ κ₀ opt
  reserve : κ₀ + (chosen d l.2).card ≤ 64*opt.1^12
  cap : (chosen d l.2).card ≤ opt.2.1
  primed : z.Primed N₀
  record : ∃ n, ∃ _ : NeZero n, ∃ (τ : Reprice.Task (Ordinary.Name m (chosen d z.params.2.2.1.2)) n)
      (root : Fin n → Fin n), ∃ ρ prior g q e,
    z.AttachedTo o K₀ costs L₀ J₀ κ₀ τ root rank H N ρ prior g q e z.kit.depot z.kit.tick

theorem Operating.eta
    (b : Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H) :
    z₁ = z₁.1.call d m l opt z₁.settings.2.2.1 z₁.settings.2.2.2 z₁.params.1 z₁.book :=
  Prod.ext rfl (Prod.ext (Prod.ext b.settings.1 (Prod.ext b.settings.2 rfl))
    (Prod.ext (Prod.ext rfl b.params) rfl))

/-! Bundle the current table, gates, ledger, and the numeric reserve into the invariant for an ordinary call. -/
theorem Operating.mk_call [NeZero n] [Fintype G]
    (mo : Watched o K₀ costs L₀ J₀ book κ₀ l τ₁ a₀.stock a₀.sheet root a₀.table R₁)
    (act : Bound.Live (a₁:=l) τ₁ a₀.sheet a₀.stock a₀.addr root a₀.table opt rank H N
      t₀ (opt.1^2) a₀.tick ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ a₀.sheet a₀.stock root R₁ g₁ q₁ e₀)
    (gates : AllGates D₁ g₁)
    (q : FrameBounds o δ k₀ H t₀ N N₀ K₁ κ₀ opt)
    (reserve : κ₀ + (chosen d l.2).card ≤ 64*opt.1^12)
    (cap : (chosen d l.2).card ≤ opt.2.1)
    (lib : Stock.Library opt.1 N₀ a₀.stock a₀.saved)
    (zv : chosen m marks = Z) (iv : chosen m ids = E₀ ∩ o.visible) :
    Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt (a₀.call d m l opt marks ids t₀ book)
      δ k₀ K₁ N₀ N rank H := by
  exact ⟨⟨rfl,rfl⟩,rfl,zv,iv,q,reserve,cap,lib,
    n,inferInstance,τ₁,root,ρ₀,prior₀,g₁,q₁,e₀,U,G,inferInstance,inferInstance,
    D₁,R₁,mo,act,info,gates⟩

end

end NR53.Branched.Rescan.Period
