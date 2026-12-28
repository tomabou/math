import GMP.Batch.Band
import GMP.Search
import UMP.HIRecordedOpen

/-!
# Driving the capacity-limited frozen solver

One logged search makes all local records. Only a hit opens a wall
program. The first search, actual visits and descriptor counts are
returned by the same execution as the new selection. These counts do
not include the time to materialize a dense table or to access a record.
-/

namespace GMP.Batch

open UMP UMP.HI UMP.HI.PhaseLink.Reduced UMP.HI.Reverse
open UMP.HI.Face.Stair UMP.Augment UMP.Dictionary UMP.Cover

variable {F : Type} [Field F] [DecidableEq F] {n r a k : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}

/-- Work on the wall catalog and the cross-unit contact stream. -/
structure Catalog where
  slots : ℕ
  rows : ℕ
  anchors : ℕ
  wires : ℕ
  contacts : ℕ
  deriving Repr

def Catalog.bound (b : Catalog) (n r a : ℕ) :=
  b.slots ≤ min (n*a) (r*a + 2*(2*n+r+2*(2*n+r+1))) ∧
  b.wires ≤ b.rows ∧ b.rows ≤ 5*(n*a) ∧ b.anchors ≤ 5*(n*a) ∧
  2*b.contacts ≤ 25*(n*r)

structure Construction (n r : ℕ) where
  pass : Logged.Pass n r
  catalog : Catalog

abbrev Build (F : Type) (n r : ℕ) :=
  Selection n → Finset (Fin r) → ℕ → State (Logged.Name n r) F →
    List (Frozen.Pivot (Logged.Name n r)) → Construction n r

def Prepared (A : PairMatrix F r n) (build : Build F n r) : Prop :=
  ∀ {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {a : ℕ}
    {t : State (Logged.Name n r) F} {ds : List (Step2 (Logged.Name n r))}
    {x y : Logged.Name n r} (h : Completed A s Z),
    Stored.unpack T = fundamental h → Layers.Ready A a s →
    (scheduleLog T (2*n+r) (a+1)).1 = .hit (t,ds) a x y →
      let z := build s Z a t (ds.map Step2.pivot)
      z.catalog.bound n r a ∧ ∀ k, Measured h a k (applyPass z.pass k)

structure Result (n r : ℕ) where
  out : Logged.Outcome n r
  tests : ℕ
  records : ℕ
  catalog : Catalog

/-- Count only scans in the actual log. There is no rerun of a successful search. -/
def run (build : Build F n r) (T : Stored.Packed F s Z) (a k : ℕ) : Result n r :=
  let z := scheduleLog T (2*n+r) (a+1)
  match z.1 with
  | .done (_,ds) => ⟨⟨s,Z,0,0⟩,z.2,ds.length,⟨0,0,0,0,0⟩⟩
  | .hit (t,ds) j _ _ =>
    let p := build s Z j t (ds.map Step2.pivot)
    ⟨applyPass p.pass k,z.2,ds.length,p.catalog⟩

structure Spec (h : Completed A s Z) (a k : ℕ) (u : Result n r) : Prop where
  pivots : Measured h a k u.out
  tests : u.tests ≤ 3*(2*n)*r
  records : u.records ≤ 2*n
  catalog : u.catalog.bound n r a

variable {build : Build F n r}

theorem Prepared.run_spec (hp : Prepared A build) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (rd : Layers.Ready A a s) (k : ℕ) :
    Spec h a k (run build T a k) := by
  have cap := Nat.le_add_right (2*n) r
  unfold run
  dsimp only
  cases sig : (scheduleLog T (2*n+r) (a+1)).1 with
  | done z =>
    obtain ⟨t,ds⟩ := z
    have stop : (scheduleLog T (2*n+r) (a+1)).1.state = (t,ds) := by rw [sig]; rfl
    obtain ⟨tests,records,_⟩ := scheduleLog_terminal h good cap stop
    have rd' := (scheduleLog_empty h good cap sig).ready
    exact ⟨⟨⟨Certificate.Exchange.of_tight h h Finset.Subset.rfl (Tight.refl h.independent _),
      Nat.zero_le _,fun _ => ⟨rd'.1,rd'.2⟩⟩,Nat.zero_le _⟩,
      tests,records,by simp [Catalog.bound]⟩
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    have stop : (scheduleLog T (2*n+r) (a+1)).1.state = (t,ds) := by rw [sig]; rfl
    obtain ⟨tests,records,_⟩ := scheduleLog_terminal h good cap stop
    obtain ⟨rfl, _⟩ := scheduleLog_open h good rd cap sig
    obtain ⟨bound,pass⟩ := hp h good rd sig
    exact ⟨pass k,tests,records,bound⟩

/-- Materialize a basis before the search using the original input columns. -/
def fromInput (build : Build F n r) (A : PairMatrix F r n) (a k : ℕ) (s : Selection n) :=
  run build (Guarded.packAt A s (Blocks.active A s)) a k

theorem Prepared.input_spec (hp : Prepared A build) (hs : Lower A s (Driver.dist a)) (k : ℕ) :
    ∃ h : Completed A s (Blocks.active A s), Spec h a k (fromInput build A a k s) := by
  obtain ⟨h,he⟩ := Certified.table_spec hs.feasible
  exact ⟨h,hp.run_spec h he ⟨hs.feasible,hs.length⟩ k⟩

def table (build : Build F n r) (A : PairMatrix F r n) (a : ℕ) (s : Selection n) :=
  report (Policy.cap r a) (fromInput build A a (Policy.cap r a) s).out

theorem Prepared.contract (hp : Prepared A build) :
    Driver.Contract A (Policy.K r) (Policy.cap r) (Search.withTables A (table build A)) := by
  refine Search.withTables_contract ?_
  intro j u hs
  obtain ⟨_,h⟩ := hp.input_spec hs (Policy.cap r j)
  exact h.pivots.1.fill.table _

end GMP.Batch
