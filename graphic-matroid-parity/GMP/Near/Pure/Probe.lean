import GMP.Near.Pure.Method
import GMP.Near.Owners

/-!
# Registration facts indexed by original row numbers

Every replica has its source row's four ranks. Whenever two
registrations belong to the same node, the corresponding original
rows lie in one and the same rectangle.
-/

namespace GMP.Near.Pure

open GMP.Near.Bins
open GMP.Near.Aggregate (feed Formed Constants)
open GMP.Near.Short (Menu Supplied pos)

variable {E : Type}

structure Uniform (f : Bool) (k : ℕ) (a : Access E) (g : Gate E) (h : Constants) : Prop where
  method : Near.Correct f (graph f k) h.static
  dispatch : ∀ z, (Aggregate.targetFormula.run z).2 ≤ h.route
  lists : Bins.Bounds a g h.bins

theorem uniform (f : Bool) (k : ℕ) (a : Access E) (g : Gate E) :
    ∃ h, Uniform f k a g h := by
  obtain ⟨C,method⟩ := graph_correct f k
  obtain ⟨D,route⟩ := Aggregate.targetFormula.bounded
  obtain ⟨rates,bounds⟩ := ordinary_bound a g
  exact ⟨⟨C,D,rates⟩,method,route,bounds⟩

variable {k C : ℕ} {s : Source k} {r : Aggregate.Axes} {N : Network} {z : Depot} {f : Bool}
  {i j : ℕ}

def address (r : Aggregate.Axes) (u i : ℕ) : Bins.Row := (u,i,pos r.1 i)

structure SourceFile (s : Source k) (r : Aggregate.Axes) (z : Depot) : Prop where
  index : ∀ i < Bins.length z, Bins.row (file z) i < s.2.2.size
  owner_lt : ∀ i < Bins.length z, owner (file z) i < owners (file z)
  ranks : ∀ i < Bins.length z,
    record (file z) i = address r (owner (file z) i) (Bins.row (file z) i)
  region : ∀ i < Bins.length z, ∀ j < Bins.length z, owner (file z) i = owner (file z) j →
    (Near.row s (Bins.row (file z) i)).1 = (Near.row s (Bins.row (file z) j)).1

theorem sourceFile (ready : Near.Ready s) (data : Formed (graph f k) C s r N)
    (regs : Records (feed N.g r) (file z)) : SourceFile s r z := by
  have pair (i) (hi : i < Bins.length z) :
      Cluster.Valid (count N.g) (owner (file z) i) ∧ Bins.row (file z) i < s.2.2.size := by
    have := data.layout.indices i (hi.trans_eq regs.length)
    rw [show registration N.g i = _ from regs.registered hi] at this
    exact this
  refine ⟨fun i hi => (pair i hi).2,?_,?_,?_⟩
  · intro i hi
    rw [regs.labels.count]
    exact Nat.lt_succ_of_le (pair i hi).1.2
  · intro i hi
    rw [owner,Bins.row,regs.value i hi]
    rfl
  intro i hi j hj same
  have eq := homogeneous data ready i (hi.trans_eq regs.length) j (hj.trans_eq regs.length)
  rw [show registration N.g i = _ from regs.registered hi,
    show registration N.g j = _ from regs.registered hj] at eq
  exact eq same

end GMP.Near.Pure

/-!
# Input conditions for activating the numerical bins

Only facts about the original rows and their rectangles are needed.
The row numbers and rectangle numbers use the original zero-based order.
-/

namespace GMP.Near.Pure

open GMP.Near.Bins
open GMP.Near.Short (Menu Supplied pos Picker)

variable {E : Type} {k B P : ℕ} {s : Source k} {r : Aggregate.Axes} {z : Depot}
    {U V : Menu} {S : Snapshot E} {a : Access E} {g : Gate E} {p : Picker E} {c d : Cuts}

def Compatible (s : Source k) (r : Aggregate.Axes) (U : Menu) :=
  ∀ i < s.2.2.size, ∀ j < s.2.2.size, (Near.row s i).1 = (Near.row s j).1 →
    ∀ l < U.copies, ∀ x : Radix.Key, U.Equal i x (pos r.1 j) →
      (U.positive l i x ↔ U.positive l j (pos r.1 j))

def Advances (s : Source k) (V U : Menu) :=
  V.width ≤ U.width ∧ ∀ i < s.2.2.size, ∀ j < V.width, ∃ l < U.width, U.cuts i l = V.cuts i j

def Reads (s : Source k) (U : Menu) (S : Snapshot E) (p : Picker E) (B : ℕ) :=
  ∀ e, S.valid e → ∀ i < s.2.2.size, ∀ j < U.width,
    let v := p.call (e,i,j)
    v.1 = U.cuts i j ∧ v.1.1 < 4 ∧ v.2 ≤ B

def Tests (s : Source k) (U : Menu) (S : Snapshot E) (g : Gate E) (P : ℕ) :=
  ∀ e, S.valid e → ∀ i < s.2.2.size, ∀ u, ∀ l < U.copies, ∀ x : Radix.Key,
    let v := g.call (e,l,u,i,x)
    (v.1 = true ↔ U.positive l i x) ∧ v.2 ≤ P

structure Names (s : Source k) (S : Snapshot E) (a : Access E) : Prop where
  active : ∀ e, S.valid e → ∀ i < s.2.2.size, (a.alive (e,i)).1 = true ↔ S.active i
  color : ∀ e, S.valid e → ∀ i < s.2.2.size, (a.palette.row.read (e,i+1)).1 = S.color i
  key : ∀ e, S.valid e → ∀ j, 0 < j → j ≤ S.references →
    (a.palette.ref.read (e,j)).1 = S.key j

theorem SourceFile.coherent (h : SourceFile s r z)
    (stock : Stock z) (ok : Compatible s r U) : U.Coherent z := by
  intro i hi l hl x
  obtain ⟨hj,eq⟩ := Short.sample_spec stock (h.owner_lt i hi) (Short.nonempty stock hi)
  dsimp only
  have ranks : (record (file z) i).2.2 = pos r.1 (Bins.row (file z) i) :=
    congrArg (fun v : Bins.Row => v.2.2) (h.ranks i hi)
  rw [ranks]
  exact ok _ (h.index _ hj) _ (h.index _ hi) (h.region _ hj _ hi eq) l hl x

theorem SourceFile.later (h : SourceFile s r z)
    (old : Supplied z V.cuts V.width c) (new : Supplied z U.cuts U.width d)
    (next : Advances s V U) : Refines c d :=
  old.later new ⟨next.1,fun i hi => next.2 _ (h.index i hi)⟩

theorem SourceFile.reads (h : SourceFile s r z) (ok : Reads s U S p B) :
    Short.Observes p S U.cuts (file z) U.width B :=
  fun e he i hi => ok e he _ (h.index i hi)

theorem SourceFile.tests (h : SourceFile s r z) (ok : Tests s U S g P) :
    U.Tests (file z) S g P :=
  fun e he i hi => ok e he _ (h.index i hi) _

theorem SourceFile.names (h : SourceFile s r z) (ok : Names s S a) :
    Honors (z,c) S a :=
  ⟨fun e he i hi => ok.active e he _ (h.index i hi),
   fun e he i hi => ok.color e he _ (h.index i hi),ok.key⟩

def zero : Menu := ⟨0,0,fun _ _ => (0,0),fun _ _ _ => False⟩

theorem first (s : Source k) (U : Menu) : Advances s zero U :=
  ⟨Nat.zero_le _,fun _ _ j h => (Nat.not_lt_zero j h).elim⟩

theorem initial (h : Stock z) : Supplied z zero.cuts zero.width Catalog.empty :=
  ⟨rfl,fun _ _ j hj => (Nat.not_lt_zero j hj).elim,
    fun _ _ j hj => (Nat.not_lt_zero j hj).elim,
    h,fun _ j hj => (Nat.not_lt_zero j hj).elim⟩

end GMP.Near.Pure

/-!
# Numerical comparisons for the geometric direct lists

Axis values may be redefined at the beginning of each epoch.
The query thresholds need only work on the requested rectangle.
-/

namespace GMP.Near.Pure

open GMP.Near.Bins
open GMP.Near.Short (Menu pos Columns)
open GMP.Near.Aggregate (Choice copy)

abbrev Values := ℕ → ℕ → ℕ

def descriptor (v : Values) : Filter.Descriptor := fun a => v a.2.1

variable {E : Type} {k C : ℕ} {s : Source k} {r : Aggregate.Axes} {z : Depot}
    {U : Menu} {S : Snapshot E} {p : Filter.Pack E} {v : Values} {q : Near.Row k}
    {x : Choice} {cols : Columns} {e : E} {rev : Bool}

def Coordinates (s : Source k) (r : Aggregate.Axes) (p : Filter.Pack E)
    (S : Snapshot E) (v : Values) (C : ℕ) :=
  ∀ e, S.valid e → ∀ i < s.2.2.size, ∀ u, ∀ j < p.k,
    let z := p.axis (e,j,address r u i)
    z.1 = v i j ∧ z.2 ≤ C

structure Probe (s : Source k) (r : Aggregate.Axes) (p : Filter.Pack E)
    (v : Values) (U : Menu) (q : Near.Row k) (x : Choice)
    (rev : Bool) (cols : Columns) (e : E) (C : ℕ) (S : Snapshot E) : Prop where
  cuts : ∀ u, ∀ i < p.k, (p.cut (e,i,u,x,cols)).2 ≤ C
  test : ∀ i, Owners.inside s q i → ∀ u, let z := p.test (e,address r u i,x,cols)
    (U.choose x rev cols i (pos r.1 i) → z.1 = true) ∧
    (Aggregate.available S x.2 i → z.1 = true → U.choose x rev cols i (pos r.1 i)) ∧ z.2 ≤ C
  same : ∀ i, Owners.inside s q i → ∀ j, Owners.inside s q j → ∀ u,
    Short.rawBit rev (pos r.1 i) cols = Short.rawBit rev (pos r.1 j) cols →
    (∀ a < p.k, let t := (p.cut (e,a,u,x,cols)).1
      v i a < t ↔ v j a < t) →
    ((p.test (e,address r u i,x,cols)).1 = true ↔
      (p.test (e,address r u j,x,cols)).1 = true)
  pair : ∀ i, Owners.inside s q i →
    U.positive (copy x false) i (pos r.1 i) ∨ U.positive (copy x true) i (pos r.1 i)

theorem SourceFile.encoded (h : SourceFile s r z) (ok : Coordinates s r p S v C) :
    Filter.Encoded p S (file z) (descriptor v) C := by
  intro e he j hj
  rw [h.ranks j hj]
  exact ok e he _ (h.index _ hj) _

theorem SourceFile.clipped (h : SourceFile s r z) (ok : Probe s r p v U q x rev cols e C S) :
    Filter.Clipped p (file z) (descriptor v) U x rev cols e C (Owners.inside s q) S := by
  refine ⟨fun j _ _ => ok.cuts (owner (file z) j),?_,?_⟩
  · intro j hj inside
    rw [h.ranks j hj]
    exact ok.test _ inside _
  intro i hi one j hj two own
  rw [h.ranks i hi,h.ranks j hj,← own]
  exact ok.same _ one _ two _

end GMP.Near.Pure
