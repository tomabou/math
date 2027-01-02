import NR53.LapwingWindowRebill
import NR53.LapwingModelSound
import NR53.LapwingStepPair
import NR53.InitLabPeriodPartialHidden
import NR53.LapwingModelParallel
import NR53.LapwingFlightStart
import NR53.LapwingFareGates
import NR53.TieLabStockIssue

/-! Synchronize the instantaneous representation and both halves of the ledger. -/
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

set_option maxHeartbeats 900000 in
theorem Shorn.instant
    (v : Shorn w c a μ π p s L A C D z R X P A₀)
    (legs : ∀ i, ι₀ ((layout τ).leg i) = (layout o.task).leg i)
    (path : Lineage o.base U₁)
    (syn : AtClock ι₀ o.base U₁ c.virtual w.root π s (currentLengths n y₀))
    (tm : Durations c y₀ w.root X)
    (rates : Restart.PairRates (layout τ) J₀ costs (effective ι₀ c.virtual o.costs π))
    (rep : TableRep o K₀ J₀ τ ι₀ U₁ C)
    (u : Unmixed τ c μ) (ids : PairedRoots τ c w.root)
    (zone : L = Restart.realm τ) (cl : ∀ i ∈ L, w.root i ∈ L)
    (sum : ∀ i j, μ i = j → μ j = i →
      rawFee n R.2.2 i + rawFee n R.2.2 j = π i + π j)
    (odd : ∀ i, s i % 2 = 1) (alt : Alt D) (leg : Legal p s (matrixForm alt)) :
    o.Instant K₀ costs J₀ τ ι₀ U₁ X (isolate L w.root) w.root
      (rawFee n R.2.2) p s P A₀ (matrixForm alt) := by
  have conf := v.tape.taped.built
  have hid (i) := (tm.hidden i).symm
  have base := syn.synced tm
  have live : Synced ι₀ o.base U₁ X w.root (rawFee n R.2.2) s :=
    base.agree (fun i z => ⟨rfl,(v.fixed i z).2.symm,rfl⟩)
  have now := rep.change base (u.basis v.unit) (u.quiet v hid)
  exact ⟨legs,path,live,ids.named v.cover zone hid,
    isolate_labels v.lower.labels v.cover.subset cl,⟨false,conf⟩,odd,v.lower.uniform,
    leg,u.rebill hid rates sum,
    fun _ t => now.read conf.operator conf.confined.one (v.stored alt) t⟩

/-! An intermediate view keeps the old integral dual and records elapsed physical time separately. -/
structure Moment (o : Ledger.Atlas F V₀ n₀ d m) (K₀ : Mat F d m)
    (costs : Fin m → ℤ) (L₀ : Prices d h) (J₀ : Selection m)
    (j₀ : ℕ) (l : Answer)
    (τ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n)
    (c : Stock F) (y : Cabinet F) (root : Fin n → Fin n)
    {U G : Type} [Fintype U] {D₁ : Family F (Fin n) U}
    (R : Hubs D₁ G) : Prop where
  units : ∀ i : ↥(chosen d l.2), Stock.axisPrice n y (Restart.Units τ i) = -(2 * L₀.price i.val) - j₀
  active : ∃ (e : Fin n ↪ Fin n₀) (D : V₀ → Act F n₀) (J : Selection m)
      (C : Matrix (Fin n) (Fin n) F) (v : Fin n → Fin n → F),
    2 * cost costs J₀ = 2 * cost costs J + o.offset D ∧
    (∀ i, e ((layout τ).leg i) = (layout o.task).leg i) ∧
    Lineage o.base D ∧
    AtClock e o.base D c.virtual root (leafPrice n (c.strip y))
      (signs (Stock.columns n y)) (currentLengths n y) ∧
    Restart.PairRates (layout τ) J costs (effective e c.virtual o.costs (leafPrice n (c.strip y))) ∧
    TableRep o K₀ J τ e D C ∧
    Phys.View C root (piles n y) (Wedge.home R) D₁.B v

/-! A walk through a fraction of a numerical unit realizes exactly the clock and pair sums of the intermediate algebraic model. -/
section
open Restart
variable {U' G' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' G'}
  {pieces' : G' → FamilyOut F (Fin n)} {h' : ℕ} {L' : Prices d h'}
variable {j₀ : ℕ}

set_option maxHeartbeats 1100000 in
theorem Model.moment [Fintype G]
    (act : Bound.Live (a₁:=l) τ₁ (Branched.start z₀ 0) c b root board opt rank H N t₀ span tick
      ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ (Branched.start z₀ 0) c root R₁ g₁ q₁ e₀)
    (mo : Bound.PartialMotion z₀ j₀ root R₁ pieces g₁ q₁ R' pieces')
    (act' : Bound.Live (a₁:=l) τ₁ (halfway z₀ j₀) c b root board opt rank H N t₀
      span (tick+j₀) ρ₀ prior₀ R' g₁ q₁ e₀)
    (u : Model o K₀ costs L₀ J₀ book κ₀ l τ₁ c (Branched.start z₀ 0) root board R₁)
    (lt : tick < span) :
    Moment o K₀ costs L₀ J₀ j₀ l τ₁ c (halfway z₀ j₀) root R' := by
  obtain ⟨e,D,J,C,f,data,ref,legs,path,syn,rates,rep,w,enc⟩ := u.active
  have col : Stock.columns n (halfway z₀ j₀) = Stock.columns n (Branched.start z₀ 0) :=
    funext fun k => (act'.station.labels.side k).symm.trans (act.station.labels.side k)
  obtain ⟨⟨f',look⟩,_⟩ := (mo.carry C f w).view mo.raw.stack.root.data
  refine ⟨?_,e,D,J,C,f',ref,legs,path,?_,?_,rep,look⟩
  · intro j
    have plain : c.virtual (Units τ₁ j).val ≠ true :=
      act.stage.image.outside _ (by rw [info.scope]; exact Restart.unit_out τ₁ j)
    have s := mo.singles (gate τ₁ j) ((info.dummies _).mpr ⟨j,rfl⟩)
    rw [info.marker] at s
    have k := rates.solo j
    change effective _ _ _ _ (Units τ₁ j) = _ at k
    rw [effective,ite_eq_right plain,← info.gates.outer _ (unit_out _ j)] at k
    exact s.trans (congrArg (fun v : ℤ => v - j₀) k)
  · rw [col]
    exact syn.advance fun i h => mo.cut_change act act' lt h
  intro i
  rw [← rates.pair]
  apply info.named.stable
  intro k a b r
  exact mo.real_sum act (info.scope.symm ▸ a) b r

end

/-! Every payable zero-grade test at the intermediate view is supported by the original matrix. -/
set_option maxHeartbeats 1400000 in
theorem Moment.supported [NeZero n] {j₀ : ℕ}
    (u : Moment o K₀ costs L₀ J₀ j₀ l τ₁ c y₀ root R₁)
    (act : Bound.Live (a₁:=l) τ₁ y₀ c b root board opt rank H N t₀ span tick ρ₀ prior₀
      R₁ g₁ q₁ e₀)
    (scope : Stock.scope R₁ (others R₁ g₁) = Restart.realm τ₁)
    (ids : PairedRoots τ₁ c root)
    (z : Stacked R₁ y₀ pieces)
    (j : Stock.Multiple δ p₁ H N t₀ c y₀ (Mark.color (layout τ₁) root
      {i | c.virtual i.val = true} (leafPrice n (c.strip y₀)))
      (Stock.columns n y₀) R₁ (others R₁ g₁) Q₁) :
    Restart.SupportedAt τ₁ pieces R₁ g₁ (Stock.axisPrice n y₀) K₀ costs J₀ := by
  obtain ⟨e,D,J,C,f,ref,legs,path,syn,rates,rep,t⟩ := u.active
  have st := act.stage
  have q := st.image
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
  have un := partner_unmixed h.lower (h.cover.trans scope) ids.flags ids.same
  have tm := act.duration h₁.lower h₁.cover
  have sound := h₁.instant legs path syn tm rates rep un ids scope cl
    sums.1 j.odd D₁.form legal
  exact sound.supported ref (j.same_parts z p) rfl

/-! Before the next feasible integer price, a zero-grade gate contact is impossible. No additional call is made by the algorithm. -/
section
open Restart
variable {U' G' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' G'}
  {pieces' : G' → FamilyOut F (Fin n)} {h' : ℕ} {L' : Prices d h'}
variable {j₀ : ℕ}

set_option maxHeartbeats 1500000 in
theorem Moment.gap [NeZero n] [Fintype G]
    (u : Moment o K₀ costs L₀ J₀ j₀ l τ₁ c y₀ root R₁)
    (act : Bound.Live (a₁:=l) τ₁ y₀ c b root board opt rank H N t₀ span tick ρ₀ prior₀
      R₁ g₁ q₁ e₀)
    (ids : PairedRoots τ₁ c root)
    (ag : ∀ i, g₁ i ↔ dummyRow τ₁ i)
    (mk : ∀ j, q₁ (gate τ₁ j) = Units τ₁ j)
    (units : ∀ j, e₀ j = Units τ₁ j)
    (z : Portals R₁ y₀ pieces g₁ q₁)
    (kp : 0 < k₀) (de : 0 < δ) (sub : SubtreeEstimate δ) (machine : Stock.Engine F k₀ δ)
    (plus : ∀ j : ↥(chosen d l.2), L'.price j.val = L₀.price j.val + 1)
    (feas : Feasible K₀ costs L' J₀ (chosen d l.2))
    (short : j₀ < 2) (i : Fin n) (k : g₁ i) :
    ∀ w, Front.fees R₁ pieces (axis F i) w → 2 - 2*y₀.1.1.2.1 ≤ w := by
  obtain ⟨Q,sv⟩ := act.stage.serve kp de sub machine
  have base := u.supported act (Bound.entry_scope act.stage.request ag units) ids z.stack sv.multiple
  have p (j : ↥(chosen d l.2)) :
      -(2 * L'.price j.val) < Stock.axisPrice n y₀ (Units τ₁ j) := by
    rw [u.units,plus]
    omega
  have aux := z.aux_of_flat
    (fun j h => Bound.old_flat act.stage j ⟨j,h,Or.inl rfl⟩)
  exact z.stack.fee_rise (z.free _ k)
    (base.no_gate feas p aux ag mk (b₀:=y₀.1.1.2.1) z.free k)

/-! The actual cabinet at a solver boundary meets the zero-duration port conditions. -/
theorem Bound.Guided.initial
    (act : Bound.Live (a₁:=l) τ₁ (Branched.start z₀ 0) c b root board opt rank H N t₀ span tick
      ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ (Branched.start z₀ 0) c root R₁ g₁ q₁ e₀)
    (gates : AllGates D₁ g₁) :
    ∃ pieces, Portals R₁ (partialStart z₀ 0) pieces g₁ q₁ := by
  obtain ⟨pieces,z⟩ := act.stage.image.branches
  have hd : ∀ i, g₁ i → R₁.hub (R₁.ofAxis i) = i := act.stage.request.display.head
  have one (i) (v : g₁ i) : SingleGate R₁ (R₁.ofAxis i) (q₁ i) := by
    refine ⟨?_,?_,(act.stage.request.display.single i v).only⟩
    · rw [hd _ v,gates.onGate _ v]
      exact one_ne_zero
    rw [hd _ v]
    exact gates.silent _ v
  exact ⟨pieces,z.first_portals gates hd one
    (fun i k => (zero_add _).trans (info.gates.quiet _ ((info.dummies _).mp k))) rfl⟩

end

end NR53.Branched.Rescan.Period
