import NR53.LapwingCrossInitial
import NR53.LapwingStepPair
import NR53.InitLabPeriodMotionReal
import NR53.InitLabPeriodGuidedAfter
import NR53.LapwingWatchModel

/-! Transfer the two-unit gap back along the actual walk. Its gate fee family is unchanged for all charges. -/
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
open Restart
variable {U' G' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' G'}
  {pieces' : G' → FamilyOut F (Fin n)} {h' : ℕ} {L' : Prices d h'}

section
variable {j₀ : ℕ}

set_option maxHeartbeats 1300000 in
theorem Model.extend_time [Fintype G] [NeZero n]
    (u : Model o K₀ costs L₀ J₀ book κ₀ l τ₁ c (Branched.start z₀ 0) root board R₁)
    (act : Bound.Live (a₁:=l) τ₁ (Branched.start z₀ 0) c b root board opt rank H N t₀ span tick
      ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ (Branched.start z₀ 0) c root R₁ g₁ q₁ e₀)
    (kp : 0 < k₀) (de : 0 < δ) (sub : SubtreeEstimate δ) (machine : Stock.Engine F k₀ δ)
    (plus : ∀ j : ↥(chosen d l.2), L'.price j.val = L₀.price j.val + 1)
    (feas : Feasible K₀ costs L' J₀ (chosen d l.2))
    (lt : tick < span)
    (a : Portals R₁ (partialStart z₀ j₀) pieces g₁ q₁) (short : j₀ < 2) :
    Portals R₁ (partialStart z₀ (j₀+1)) pieces g₁ q₁ := by
  obtain ⟨U',G',fu,fg,D',R',pieces',mo,act'⟩ := act.partial_advance a short.le lt
  have cur := u.moment act info mo act' lt
  have z := cur.gap act' info.named info.dummies info.marker info.units mo.raw
    kp de sub machine plus feas short
  have tm : (halfway z₀ j₀).1.1.2.1 = 0 - (j₀:ℤ) := ((Front.walk a.stack).fixed_gates a).2.2
  refine ⟨⟨⟨a.stack.root.data,a.stack.root.pair,a.stack.root.base,a.stack.root.same⟩,
    a.stack.clean,a.stack.saved⟩,a.gates,a.head,a.single,a.free,?_⟩
  intro i h w q
  rw [← mo.fees i h] at q
  have b := z i h w q
  change 2*((↑(j₀+1:ℕ):ℤ) - 0) ≤ w
  omega

end

/-! Each free singleton has its price raised by one, because its physical tip falls by two. -/
theorem Bound.Motion.updated {u : Fin n₀ → ℤ} [Fintype G]
    (act : Bound.Live (a₁:=l) τ₁ (Branched.start z₀ 0) c b root board opt rank H N t₀ span tick
      ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ (Branched.start z₀ 0) c root R₁ g₁ q₁ e₀)
    (mo : Bound.Motion z₀ root R₁ pieces g₁ q₁ R' pieces')
    (act' : Bound.Live (a₁:=l) τ₁ (Branched.start (moved z₀ 1) 0) c b root board opt rank H N t₀
      span (tick+2) ρ₀ prior₀ R' g₁ q₁ e₀)
    (plus : ∀ j : ↥(chosen d l.2), L'.price j.val = L₀.price j.val + 1)
    (rates : Rates (layout τ₁) J₁ costs L₀ (effective ι₀ c.virtual u
      (leafPrice n (c.strip (Branched.start z₀ 0))))) :
    Rates (layout τ₁) J₁ costs L' (effective ι₀ c.virtual u
      (leafPrice n (c.strip (Branched.start (moved z₀ 1) 0)))) := by
  have next := info.after mo act'
  constructor
  · intro i
    rw [← rates.pair]
    apply info.named.stable
    intro k a b e
    exact mo.real_sum act (info.scope.symm ▸ a) b e
  intro j
  have away := Restart.unit_out τ₁ j
  have plain : c.virtual (Units τ₁ j).val ≠ true :=
    act.stage.image.outside _ (by rw [info.scope]; exact away)
  have s := mo.singles (gate τ₁ j) ((info.dummies _).mpr ⟨j,rfl⟩)
  rw [info.marker] at s
  have k := rates.solo j
  change effective _ _ _ _ (Units τ₁ j) = _ at k ⊢
  rw [effective,ite_eq_right plain,← info.gates.outer _ away] at k
  rw [effective,ite_eq_right plain,← next.gates.outer _ away,plus]
  change z₀.1.1.2 (Units τ₁ j).val = _ at k
  change (moved z₀ 1).1.1.2 (Units τ₁ j).val = _
  omega

/-! Moving the prices leaves both visible selections unchanged. -/
section
variable {j₀ : ℕ}

set_option maxHeartbeats 1600000 in
theorem Watched.advance [Fintype G] [NeZero n]
    (u : Watched o K₀ costs L₀ J₀ book κ₀ l τ₁ c (Branched.start z₀ 0) root board R₁)
    (act : Bound.Live (a₁:=l) τ₁ (Branched.start z₀ 0) c b root board opt rank H N t₀ span tick
      ρ₀ prior₀ R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ (Branched.start z₀ 0) c root R₁ g₁ q₁ e₀)
    (kp : 0 < k₀) (de : 0 < δ) (sub : SubtreeEstimate δ) (machine : Stock.Engine F k₀ δ)
    (plus : ∀ j : ↥(chosen d l.2), L'.price j.val = L₀.price j.val + 1)
    (feas : Feasible K₀ costs L' J₀ (chosen d l.2))
    (lt : tick < span)
    (gates : AllGates D₁ g₁) :
    let y := Branched.start (moved z₀ 1) 0
    ∃ (U' G' : Type) (_ : Fintype U') (_ : Fintype G')
      (D' : Family F (Fin n) U') (R' : Hubs D' G'),
      Watched o K₀ costs L' J₀ book κ₀ l τ₁ c y root board R' ∧
      Bound.Live (a₁:=l) τ₁ y c b root board opt rank H N t₀ span (tick+2)
        ρ₀ prior₀ R' g₁ q₁ e₀ ∧
      Bound.Guided (a₁:=l) τ₁ y c root R' g₁ q₁ e₀ ∧ AllGates D' g₁ := by
  intro y
  obtain ⟨parts,init⟩ := info.initial act gates
  have first := u.model.extend_time act info kp de sub machine plus feas lt init (by decide)
  have full := u.model.extend_time act info kp de sub machine plus feas lt first (by decide)
  obtain ⟨U',G',fu,fg,D',R',pieces',mo,act'⟩ := act.advance full lt
  refine ⟨U',G',fu,fg,D',R',?_,act',
    info.after mo act',mo.raw.gates⟩
  obtain ⟨e,D,J,C,f,vis,data,ref,legs,path,syn,rates,rep,w,enc⟩ := u.active
  have col : Stock.columns n (Branched.start (moved z₀ 1) 0) =
      Stock.columns n (Branched.start z₀ 0) :=
    funext fun k => (act'.station.labels.side k).symm.trans (act.station.labels.side k)
  obtain ⟨f',look⟩ := ((mo.carry C f w).view mo.settled.stack.root.data).1
  refine ⟨feas,u.visible,by rw [col]; exact u.paint,e,D,J,C,f',vis,data,ref,legs,path,?_,
    Bound.Motion.updated act info mo act' plus rates,rep,look,?_⟩
  · rw [col]
    exact syn.advance (fun _ h => mo.cut_change act act' lt h)
  rw [col]
  exact enc

end

end NR53.Branched.Rescan.Period
