import NR53.LapwingVisibleAtom
import NR53.TieLabStockIssue
import NR53.TieLabStockWindow
import NR53.LapwingVisibleReads
import NR53.LapwingVisibleFlight
import NR53.InitLabPeriodIdleFlight
import NR53.LapwingWatchModel

/-! Project the actual readout to visible legs without exposing hidden labels to the comparison model. -/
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

section
open Mark
variable {layout₀ : Layout m S₀ n} {lit : Mem Bool}

theorem Stock.Served.read_axis
    (sv : Stock.Served R₁ y₀ c t₁ b u₀ root board g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v)
    (names : Branched.Names layout₀ b) (k : Fin m) (on : k ∈ Stock.window m c b) :
    layout₀.leg (k,false) ∈ chosenAxes (atoms m n (route m n b u₀))
        (chosen (m+n) v.1.2.2.2) ↔ k ∈ chosen m v.1.2.2.2 := by
  obtain ⟨_,_,h,_⟩ := sv.solved.2.2.2.2.1.2
  have i := sv.source.image
  obtain ⟨_,_,j⟩ := i.casting
  rw [sv.visible.names le_rfl,sv.visible.names (Nat.le_add_right m n)]
  exact (Stamp.issued sv.multiple.lit i.pins h).real_axis names i.owners j.marks k on

end

/-! The emitted real mask has no hidden entries. -/
section
open scoped symmDiff

theorem Stock.Served.window_only
    (sv : Stock.Served R₁ y₀ c t₁ b u₀ root board g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v) :
    chosen m v.1.2.2.2 ⊆ Stock.window m c b := by
  obtain ⟨_,_,h,_⟩ := sv.solved.2.2.2.2.1.2
  intro i hi
  rw [sv.visible.names (Nat.le_add_right m n)] at hi
  obtain ⟨j,eq⟩ := (Stamp.issued sv.multiple.lit sv.source.image.pins h).real i
    (by rw [chosen_iff] at hi ⊢; exact hi)
  exact sv.source.shown eq

/-! The paid solver mask agrees with the visible part of the pivot recorded in the answer. -/
theorem Stock.Served.visible_read
    (sv : Stock.Served R₁ y₀ c t₁ b u₀ root board g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v)
    (names : Branched.Names (layout τ₁) b)
    (screen : Stock.window m c b = o.visible)
    (seen : chosen m l.1 = J₁)
    (pick : ∀ i : Fin n,
      Mark.spread (Mark.route m n b u₀) v.1.2.2.2 (m+n) i.val = true ↔ i ∈ Δ) :
    o.Reads J₁ τ₁ Δ (chosen m v.2.1) := by
  intro i
  have g : i ∈ chosen m v.1.2.2.2 ↔ (layout τ₁).leg (i,false) ∈ Δ ∧ i ∈ o.visible := by
    have z (on : i ∈ o.visible) : (layout τ₁).leg (i,false) ∈ Δ ↔ i ∈ chosen m v.1.2.2.2 :=
      (pick _).symm.trans ((Mark.axes ..).trans (sv.read_axis names i (screen.symm ▸ on)))
    constructor
    · intro h
      have on : i ∈ o.visible := screen ▸ sv.window_only h
      exact ⟨(z on).mpr h,on⟩
    exact fun h => (z h.2).mp h.1
  rw [sv.picked (Nat.le_add_right m n),mem_symmDiff,seen,g]

/-! Store the mask and its comparison invariant together with the actual request. -/
set_option maxHeartbeats 1300000 in
theorem Bound.Live.read_flight [NeZero n]
    (act : Bound.Live (a₁:=l) τ₁ y₀ c b root board opt rank H N t₀ span tick ρ₀ prior₀
      R₁ g₁ q₁ e₀)
    (sv : Stock.Served R₁ y₀ c (Mark.color (layout τ₁) root {i | c.virtual i.val = true}
      (leafPrice n (c.strip y₀))) b (Bottom.names y₀) root (Bottom.refresh (c.strip y₀) board)
      g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v)
    (screen : Stock.window m c b = o.visible)
    (seen : chosen m l.1 = J₁)
    (ink : o.Lit (chosen m l.1) (fun i => Stock.columns n y₀ ((layout τ₁).leg (i,false)) = true))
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
    ReadFlight o K₀ costs L₀ J₀ book κ₀ x (chosen d l.2) v.2 b head
      (currentLengths n y₀) (Uncut.thin (c.strip y₀)).2 (Roll.depth (Roll.layer (c.strip y₀)))
      rank H t₀ span tick N opt := by
  intro x supply ask
  rw [show e₀ = Restart.Units τ₁ from funext units] at ask
  have lens := act.lengths_at hid
  rw [← eq] at lens
  have gates := gate.with_prices (π':=π) (fun i e => snd.outside i (by rwa [snd.names.zone]))
  exact ⟨sv.subset,feas,act.window,τ₁,ι₀,U₁,J₁,X,μ,root,π,Stock.axisPrice n y₀,
    Stock.columns n y₀,P,A₀,matrixForm D₁.form,Δ,
    by rw [← seen]; exact ink,sv.visible_read act.keys screen seen ask.ready.picks,act.keys,names,data,ref,snd,ask,gates,
    large,lens,time,supply,row_cap act.stage.request,c.virtual,act.carried sv,fun _ h => h⟩

/-! The solver call returns both the tight-set comparison and a visible mask for the next exchange. -/
set_option maxHeartbeats 2300000 in
theorem Watched.issue [NeZero n]
    (u : Watched o K₀ costs L₀ J₀ book κ₀ l τ₁ c y₀ root board R₁)
    (act : Bound.Live (a₁:=l) τ₁ y₀ c b root board opt rank H N t₀ span tick ρ₀ prior₀
      R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ y₀ c root R₁ g₁ q₁ e₀)
    (sv : Stock.Served R₁ y₀ c (Mark.color (layout τ₁) root {i | c.virtual i.val = true}
      (leafPrice n (c.strip y₀))) b (Bottom.names y₀) root (Bottom.refresh (c.strip y₀) board)
      g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v) :
    let x := Stock.actual n m d c y₀ (Bottom.refresh (c.strip y₀) board) b (Bottom.names y₀) l v
    Stock.Reflects (l:=l) R₁ y₀ g₁ e₀ K₀ costs L₀ J₀ ∧
    ReadFlight o K₀ costs L₀ J₀ book κ₀ x (chosen d l.2) v.2 b y₀.1.1.1.1.2.1
      (currentLengths n y₀) (Uncut.thin (c.strip y₀)).2 (Roll.depth (Roll.layer (c.strip y₀)))
      rank H t₀ span tick N opt ∧
    (¬(chosen d v.2.2).card < (chosen d l.2).card →
      (Stock.cargo opt.1 n m d (Stock.noBook c) y₀ (Bottom.refresh (c.strip y₀) board)
        b (Bottom.names y₀) l v).Sound rank H t₀ N ∧
      Ledger.Boundary o K₀ costs L₀ J₀ book κ₀ x (chosen d l.2) v.2 b y₀.1.1.1.1.2.1
        (currentLengths n y₀) (Uncut.thin (c.strip y₀)).2 (Roll.depth (Roll.layer (c.strip y₀)))
        rank H t₀ span tick N opt (fun J _ => chosen m v.2.1 = J)) := by
  intro x
  obtain ⟨e,D,J,C,f,seen,data,ref,legs,path,syn,rates,rep,t,enc⟩ := u.active
  have st := sv.source
  have q := st.image
  have j := sv.multiple
  obtain ⟨parts,z⟩ := q.branches
  obtain ⟨sh,cfg⟩ := act.timed
  obtain ⟨X,P,A₀,h,r⟩ := j.screen z st.display cfg t q.pins q.outside q.still
  have y := Mark.boundary h.lower h.cover cfg q.fixed
    (fun i => (Stock.view_closed t q.fixed i).mpr) (q.large st.display j)
  have cl : ∀ i ∈ Stock.scope R₁ (others R₁ g₁), root i ∈ Stock.scope R₁ (others R₁ g₁) :=
    fun i => (Stock.view_closed t q.fixed i).mp
  have legal : Legal (Stock.axisPrice n y₀) (signs (Stock.columns n y₀)) (matrixForm D₁.form) :=
    fun i => (z.root.priced i).lower
  obtain ⟨Y,Q,A₁,h₁,p⟩ := h.project r y j.odd
  have sums := h.sums y j.odd
  have un := partner_unmixed h.lower (h.cover.trans info.scope) info.named.flags info.named.same
  have tm := act.duration h₁.lower h₁.cover
  have sound := h₁.persistent legs path syn tm rates rep un info.named info.scope cl
    sums.1 sums.2 j.odd D₁.form legal
  have same := sound.reflects ref z (j.same_parts z p) rfl rfl
  refine ⟨?_,?_⟩
  · rw [show e₀ = Restart.Units τ₁ from funext info.units]
    exact same

  have ask := Shorn.pivot (γ:=Stock.columns n y₀)
    (t₁:=Mark.color (layout τ₁) root {i | c.virtual i.val = true} (leafPrice n (c.strip y₀)))
    (R:=startHubs R₁ y₀.1.1) h₁ p D₁.form legal enc
    (Mark.partner_side (γ:=Stock.columns n y₀) h.lower)
    q.owners q.outside q.fixed cl st.request.saved st.request.away sv.solved
  let w := primed n (Bottom.refresh (c.strip y₀) board).1 (Observed.stack n (c.strip y₀))
    (Bottom.names y₀) c
  have a := sv.visible.request w rfl ask
  have f₁ := st.shipping act.back j h₁.trace
    (Stock.shipment n m d c y₀ (Bottom.refresh (c.strip y₀) board) b (Bottom.names y₀) l v).2.2
  constructor
  · exact act.read_flight sv (u.window act.keys) seen u.paint info.head info.units info.gates data ref
      u.feasible sound (q.big st.display j tm.hidden) (fun i => (tm.hidden i).symm)
      (timed_of_duration tm) rfl f₁.2.2.1 a
  intro stall
  exact act.boundary (fun J _ => chosen m v.2.1 = J) sv stall
    (by rw [sv.idle_pairs stall]; exact seen) info.head info.units info.gates data ref u.feasible sound
    (q.big st.display j tm.hidden) (fun i => (tm.hidden i).symm) (timed_of_duration tm)
    rfl f₁.2.2.1 a

end

end NR53.Branched.Rescan.Period
