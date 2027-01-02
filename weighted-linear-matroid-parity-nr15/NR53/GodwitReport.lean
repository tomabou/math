import NR53.RailContract
import NR53.AvocetResult

/-! Reuse the edit list and the next shears returned by the controller. The list accounts for a change of pin or of activity, including all nontrivial openings and relabelings. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable {a₀ : TagTable} {g₉ : Log.Book} {ν : Fin n → ℕ}
  {S₀ S₂ labels ps ps' entries : Mem ℕ}
variable {a₁ a₂ : Filing} {f₀ : Reserve.Shelf}
  {d₁ : Drawer F}
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ζ : Pocket F} {raw : Mem (Pile F)} {z₀ : Layers} {bs : Borders.Lines}
  {order₉ : Bins} {r₆ : Filled F} {read : Peek F}
  {D₆ M₉ A₉ B₉ L₉ C₉ K₉ : ℕ} {x₀ : Cabinet F}
variable {clock₀ : PriceClock} {r₈ : PinnedOut F} {E₉ : ℕ}
variable {s₉ : TimedOut F} {p₉₀ : GroupPanel F}
variable {ρ₀ : Fin n → ℕ} {level₀ steps₀ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {r₉ : ControlOut F}
variable {v₇ : Continuation F} {al : Alert F} {dim₀ : ℕ}

section

def revision (z : ControlOut F) := z.1.1.1.1.2.2.1
def nextShear (z : ControlOut F) := z.1.1.1.1.1.1.2
def pathsOut (z : ControlOut F) := z.1.1.1.1.1.2
def flipsOut (z : ControlOut F) := z.1.1.1.1.1.1.1.2.2

structure Reports (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (d : Reserve.Shelf) : Prop where
  listed : ∃ A : Finset (Fin n), ListsAxes d A
  pin : ∀ i : Fin n, ¬hit d i.val → w.guide.stage.pin i = y.guide.stage.pin i
  active : ∀ i : Fin n, ¬hit d i.val → (w.guide.active i ↔ y.guide.active i)
  before : ∀ i : Fin n, i ∈ splitting w → hit d i.val
  after : ∀ i : Fin n, i ∈ y.relabeled → hit d i.val

def extraBudget (w : Look R x P) (S : ℕ) := axisReserve w + w.dueSum*S

def Reported (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (S cost : ℕ) (z : ControlOut F) :=
  Reports w y (revision z) ∧ ShearsFor y (nextShear z) ∧
  RoutesFor w y (hopBack x).1.1.1.1.2.1 (pathsOut z) ∧ Flips w.ranksIn y.ranksIn (flipsOut z) ∧
    (revision z).1.1+1 + extraBudget y S ≤ extraBudget w S + cost

include y in
theorem Scanned.reports (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (a : Log.Listed roots w.openingRoots)
    (z : ListsAxes f₀ (allEdits w y (c.changesAt s roots))) : Reports w y f₀ := by
  refine ⟨⟨_,z⟩,fun i g => edit_pins y (mt (z.has i).mpr g),
    fun i g => p.edit_active y r a (mt (z.has i).mpr g),?_,?_⟩
  · exact fun i v => (z.has i).mpr (mem_union_left _ (mem_union_left _ v))
  exact fun i v => (z.has i).mpr (mem_union_left _ (mem_union_right _ v))

end

/-! Account for each reported position by a drop in the axis or root potential or by the price of the current event. -/
section

include y in
theorem Scanned.reports_charge (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (a : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) (o : Ordered n x)
    (z : ListsAxes f₀ (allEdits w y (c.changesAt s roots))) :
    f₀.1.1+1 + extraBudget y c.speed ≤ extraBudget w c.speed + c.changes := by
  obtain ⟨⟨_,g⟩,⟨f⟩⟩ := available_proof w
  have v := p.edits_price y r a b z
  have t := drop_reserve y g o f
  have m := surcharge_plus (c:=c) y b
  unfold extraBudget
  omega

set_option maxHeartbeats 1500000 in
include y in
theorem ControlResult.reports (d : ControlResult h y C M₉ K A₉ B₉ C₉ K₉ (r₉,τ))
    (hx : c.chart = litData (hopBack x).1.1) (r : logFactor n ≤ c.β)
    (a : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card)
    (o : Ordered n x) : Reported w y c.speed c.changes r₉ := by
  obtain ⟨⟨⟨v₀,T,t₁,e₀,j₀,m₀,l₀,p,G,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,O₀,S₀⟩,a₁⟩,a₂,_⟩ := d
  have e := congrArg (fun u : Front.Data F => u.2.1) hx
  rw [e] at J₀
  exact ⟨p.reports y r a Y,R₀,J₀,Q₀,p.reports_charge y r a b o Y⟩

end

/-! Keep the complete output of the same scanner run. Its continuation, change report, rank certificate and running time are linked by one specification. -/
structure Detailed (F : Type) [Field F] [DecidableEq F] where
  code : Code F (ScanJob F) (ControlOut F)
  C : ℕ
  M : ℕ
  K : ℕ
  A : ℕ
  B : ℕ
  D₁ : ℕ
  E : ℕ
  pos : 0 < C
  advance : ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {J dim d t : ℕ} {base : Mem ℕ} {ρ : Fin n → ℕ} {S : Finset ℕ} {v : Continuation F}
      {x₀ : Cabinet F} {al : Alert F},
    Carries w J base ρ S v → Scheduled w dim al → w.Conforms base →
    slotSafe J (t+1) n v → Along w x₀ d → n ≤ 2^J →
    ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
    let z := code.run (scheme n J dim x₀ d base,al,v)
    Moved w y J dim C M K A B D₁ E t base al ρ S (extractNext z.1,z.2) ∧
    Reported w y (unitPrice n J dim) (updateCost x n J dim al.2.1.1) z.1

def Detailed.scanner (p : Detailed F) : Scanner F := by
  refine ⟨p.code.seq (recover F),p.C,p.M,p.K,p.A,p.B,p.D₁,p.E,p.pos,?_⟩
  intro n U H _ D R x P w J dim d k base ρ S v x₀ al a z rule cap b width y
  rw [Code.run,recover_run,add_zero]
  exact (p.advance a z rule cap b width y).1

set_option maxHeartbeats 5000000 in
theorem detailed_exists (F : Type) [Field F] [DecidableEq F] : Nonempty (Detailed F) := by
  obtain ⟨p,C,M,K,A,B,D₁,E,pos,t⟩ := sparse_leaf F
  obtain ⟨L,q,eq⟩ := fixed_presentJob F
  refine ⟨⟨q.seq p,C,M,K+L,A,B,D₁,E,pos,?_⟩⟩
  intro n U H _ D R x P w J dim d k base ρ S v x₀ al a z rule cap b width y
  let c := a.environment z.toNotified rule cap
  have h := a.opening z.toNotified rule cap
  obtain ⟨⟨ζ,δ⟩,⟨f⟩⟩ := available_proof w
  have raw := a.directed z.toNotified rule cap b
  have ok := t h z.bound raw a.regime a.bins z.coeff a.prices a.panel
    rfl le_rfl width (runway_use cap) δ f a.peaks.table a.peaks.aligned y
  have g := ok.progress y rfl cap
  let s := (scheme n J dim x₀ d base,al,v)
  have pr := (eq s).1.trans (presented a z.toNotified rule cap b)
  dsimp only [Code.run]
  rw [pr]
  exact ⟨to_moved y a z.toNotified rule cap g (eq s).2,
    ok.reports y rfl le_rfl z.roots z.bound b.present⟩

end NR53.Front.Look.ScanEnv
