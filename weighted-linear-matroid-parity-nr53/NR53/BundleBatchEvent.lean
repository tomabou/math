import NR53.BundleMetaInput
import NR53.BundleMetaTables

/-! A root is opened exactly when an old non-wide active axis has a nonempty stack ending now. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {ρ : Fin n → ℕ} {base old ranks : Mem ℕ}
  {i j : Fin n} {k l β : ℕ}
open Reserve.ByKey

section
variable {o : Ids} {g : Mem Bool} {r : ShiftSource F}

section
open Classical

def now (r : ShiftSource F) (i : ℕ) :=
  let a := r.2.2.1 i
  Reserve.oldAt r.1.1 i && !wideAt r.1.1 i && decide (0 < a.1) && decide (a.1 = r.2.2.2)

theorem root_iff (w : Look R x P) (i : Fin n) :
    now (shiftSource x n β) i.val = true ↔ i ∈ w.openingRoots := by
  have t : w.opening (w.parts.ofAxis i) ↔
      w.guide.stage.level i = 1 ∧ endsAt (piles n x i) (elapsed x) :=
    (w.flags i).symm.trans (w.flagged i)
  simp only [now,shiftSource,shortPile,tab_in _ _ i.isLt]
  change (Reserve.oldAt (setup x n β).1 i.val && !wideAt (contact x) i.val &&
    decide (0 < (piles n x i).1) && decide ((piles n x i).1 = elapsed x)) = true ↔ _
  have no : (!wideAt (contact x) i.val) = true ↔ w.guide.stage.level i ≠ 2 := by
    rw [Ne,← w.wide]
    cases wideAt (contact x) i.val <;> decide
  simp only [Bool.and_eq_true,decide_eq_true_eq,no,w.setup_old,
    openingRoots,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨⟨a,v⟩,d⟩,r⟩
    obtain ⟨k,z⟩ := w.low_active a v
    exact ⟨t.mpr ⟨k,d,r⟩,z⟩
  rintro ⟨o,p⟩
  have a := w.opening_active o
  rw [p] at a
  obtain ⟨b,d,r⟩ := t.mp o
  exact ⟨⟨⟨a,by omega⟩,d⟩,r⟩

end

/-! Enumerate each opening root once. The bit and the list are two parts of a single checked shelf. -/
def dueList (r : ShiftSource F) := lists (fun _ => 0) (now r) id r.1.2.2.1 0

theorem dueList_ok (w : Look R x P) :
    let q := dueList (shiftSource x n β)
    Exact q ∧ ∀ k, hit q k ↔ ∃ i ∈ w.openingRoots, i.val = k := by
  obtain ⟨e,d⟩ := list_spec (fun _ => 0) (now (shiftSource x n β)) id n
  refine ⟨e 0,fun l => (d 0 l).trans ?_⟩
  constructor
  · rintro ⟨j,u,v,_,rfl⟩
    exact ⟨⟨j,u⟩,(root_iff w _).mp v,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨i.val,i.isLt,(root_iff w i).mpr h,rfl,rfl⟩

end

/-! Raw arguments to an event. Metadata are computed from the grid-free chart. -/
section
open Reserve.Panel Skew.Hubs.EndTime Wedge.Ladder
variable {J H' dim : ℕ} {S : Finset ℕ} {book₀ : OrderTree.Log.Book}
  {π₀ : Alarm.Plan} {d : Alarm.Record} {pl : Scope.Plate F} {c : w.ScanEnv}
  {tabs : Tables} {roots : Reserve.Shelf}

abbrev Job (F : Type) :=
  (Front.Data F × Manual F) × (Scope.Plate F × ℕ) × Alarm.Record × Mem ℕ × Mem ℕ

def job (x : Cabinet F) (n β J : ℕ) (G : OrderTree.Log.Book)
    (base : Mem ℕ) (pl : Scope.Plate F) (dim : ℕ) (d : Alarm.Record)
    (old ranks : Mem ℕ) : Job F :=
  ((dropGrid (litData (hopBack x).1.1),bareManual (manual x n β J G base)),(pl,dim),d,old,ranks)

def getFields (z : Job F) : Fields F :=
  ((z.1.2.1.2.1,z.1.1),z.1.2.2.2,z.2.2.2)

def getRoots (z : Job F) := z.1.2.1.2

theorem build_job :
    build (getFields (job x n β J book₀ base pl dim d old ranks)) =
      build (fields x n β base old ranks) := rfl

end

/-! Use an injective map into the set of actual root numbers to pay for every index read by the initializer. -/
section
variable {o : Ids} {g : Mem Bool} {r : ShiftSource F}
open Classical

structure Due (w : Look R x P) (y : Reserve.Shelf) : Prop where
  exacts : Exact y
  enumerates : Log.Listed y.1 w.openingRoots
  small : y.1.1 ≤ w.openingRoots.card
  flags : ∀ i : Fin n, w.guide.active i → (y.2 i.val = true ↔ w.opening (w.parts.ofAxis i))

theorem compact_ids {y : Reserve.Shelf} {B : Finset (Fin n)} (p : Exact y)
    (q : ∀ k, hit y k ↔ ∃ i ∈ B, i.val = k) :
    y.1.1 ≤ B.card := by
  have h : #(range y.1.1) ≤ #(B.image Fin.val) := by
    apply card_le_card_of_injOn y.1.2
    · intro i a
      exact mem_image.mpr ((q _).mp ⟨i,mem_range.mp a,rfl⟩)
    intro i a j b
    exact p.1 i (mem_range.mp a) j (mem_range.mp b)
  rw [card_range] at h
  exact h.trans card_image_le

theorem Due.of_hits {y : Reserve.Shelf} (p : Exact y)
    (q : ∀ k, hit y k ↔ ∃ i ∈ w.openingRoots, i.val = k) : Due w y := by
  have d : Log.Listed y.1 w.openingRoots := by
    intro i
    change i ∈ w.openingRoots ↔ hit y i.val
    rw [q]
    exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨j,e,k⟩ => (show j = i from Fin.ext k) ▸ e⟩
  refine ⟨p,d,compact_ids p q,?_⟩
  intro i a
  rw [p.2]
  refine (d i).symm.trans ?_
  rw [openingRoots,mem_filter]
  exact ⟨fun t => t.2.1,fun h =>
    ⟨mem_univ _,h,(w.low_active a (by rw [w.shortening i h];decide)).2⟩⟩

/-! Scalar stack probes and a keyed pass produce both representations of the expiry events. -/
section
open Nested

theorem due_ok (w : Look R x P) : Due w (dueList (shiftSource x n β)) :=
  Due.of_hits (dueList_ok w).1 (dueList_ok w).2

end

end

/-! Pay the directory construction and root passes before entering the marked rank loop. -/
section
open Reserve.Panel Skew.Hubs.EndTime Wedge.Ladder
variable {J H' dim : ℕ} {S : Finset ℕ} {book₀ : OrderTree.Log.Book}
  {π₀ : Alarm.Plan} {d : Alarm.Record} {pl : Scope.Plate F} {c : w.ScanEnv}
  {tabs : Tables} {roots : Reserve.Shelf}

/-! Build the logical checkpoint from an event described by its record, carried ranks, memo, order tree and numerical view. -/
section

structure EventData (w : Look R x P) where
  plan : Alarm.Plan
  events : Alarm.Record
  J : ℕ
  tree : OrderTree.Log.Book
  allocated : Finset ℕ
  plate : Scope.Plate F
  dim : ℕ
  base : Mem ℕ
  old : Mem ℕ
  ranks : Mem ℕ
  ρ : Fin n → ℕ
  Z : Fin n → Finset w.peel.Free
  V : w.afterHubs.Resolution
  ranked : Ranked w.guide ρ
  schedule : w.Timetable ρ Z
  inj : Function.Injective ρ
  timed : w.Ranks ρ ranks
  notices : Output plan x events
  file : Log.Shows J allocated tree w.dye w.ranksIn ρ
  room : tree.1.2 + 3*n < OrderTree.limit J
  grid : (litData (hopBack x).1.1).2.2.1 = shine dim plate
  rule : w.Conforms base
  memo : w.Memorized ρ base old

namespace EventData
variable (a : EventData w)

def source := job x n (logFactor n) a.J a.tree a.base a.plate a.dim a.events a.old a.ranks
def tables := build (getFields a.source)
def expired := dueList (getRoots a.source)

theorem built : Built w a.ρ a.base a.old a.tables := by
  rw [tables,source,build_job]
  exact build_ok a.timed

theorem expires : Due w a.expired := due_ok w

def env : w.ScanEnv :=
  ⟨a.plan,a.events,logFactor n,a.J,a.tree,a.allocated,a.J,litData (hopBack x).1.1,a.plate,a.dim,
    a.tables.2.2.1,a.tables.2.1.1,a.tables.2.1.2,a.expired.2,a.base,directMemo a.old,a.tables.1.2,
    a.ranks,a.ρ,a.Z,a.V,a.ranked,a.schedule,a.inj,a.timed,a.notices,a.file,w.next.root.lit,
    a.grid,logFactor_pos n,a.built.roster,a.rule,a.memo,a.built.pins,a.built.outline,
    a.expires.flags,w.initialDocket,directSupply x n,direct_fits x n _⟩

end EventData

end

end

end NR53.Front.Look.ScanEnv
