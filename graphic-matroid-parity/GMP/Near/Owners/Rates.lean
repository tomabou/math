import GMP.Near.Owners.Lookup
import GMP.Near.Catalog.Extent

/-!
# Numerical promises restricted to the actual query rectangle

Only rows in the queried rectangle can participate in a direct
dispatch. The threshold observer is never called for an empty owner.
-/

namespace GMP.Near.Filter

open GMP.Near.Bins (Snapshot File row record entries owner)
open GMP.Near.Aggregate (Choice)
open GMP.Near.Short (Menu Columns)

variable {E : Type} {p : Pack E} {s : File} {f : Descriptor} {U : Menu} {x : Choice}
  {rev : Bool} {cols : Columns} {e : E} {C : ℕ} {d : Cell.Chart} {R : ℕ → Prop} {S : Snapshot E}

structure Clipped (p : Pack E) (s : File) (f : Descriptor)
    (U : Menu) (x : Choice) (rev : Bool) (cols : Columns) (e : E) (C : ℕ)
    (R : ℕ → Prop) (S : Snapshot E) : Prop where
  cuts : ∀ j < entries s, R (Bins.row s j) → ∀ i < p.k,
    (p.cut (e,i,owner s j,x,cols)).2 ≤ C
  test : ∀ j < entries s, R (Bins.row s j) → let z := p.test (e,record s j,x,cols)
    (accepted U x rev cols (record s j) → z.1 = true) ∧
    (Aggregate.available S x.2 (record s j).2.1 → z.1 = true →
      accepted U x rev cols (record s j)) ∧ z.2 ≤ C
  same : ∀ j < entries s, R (Bins.row s j) → ∀ l < entries s, R (Bins.row s l) →
    owner s j = owner s l →
    let r := record s j
    let u := record s l
    Short.rawBit rev r.2.2 cols = Short.rawBit rev u.2.2 cols →
    (∀ i < p.k, let t := (p.cut (e,i,r.1,x,cols)).1
      f r i < t ↔ f u i < t) →
    ((p.test (e,r,x,cols)).1 = true ↔ (p.test (e,u,x,cols)).1 = true)

theorem Offered.clip (a : Offered p s f U x rev cols e C) (R : ℕ → Prop) (S : Snapshot E) :
    Clipped p s f U x rev cols e C R S := by
  refine ⟨fun j h _ => a.cuts j h,?_,?_⟩
  · intro j hj _
    obtain ⟨same,cost⟩ := a.test j hj
    exact ⟨same.mpr,fun _ => same.mp,cost⟩
  intro j hj _ l hl _ owner _ _ raw cuts
  exact (a.test j hj).1.trans ((a.same _ hj _ hl owner raw cuts).trans (a.test l hl).1.symm)

theorem Clipped.demand (v : Clipped p s f U x rev cols e C R S)
    (h : Listed d s) (valid : ∀ i < Cell.length d, R (Cell.label d i)) :
    Support p d e S f (rev,cols) x (wanted U (rev,cols) x d) C := by
  have rowOk (i) (hi : i < Cell.length d) :
      ∃ j < entries s, record s j = Filter.row d i ∧ R (Bins.row s j) := by
    obtain ⟨j,hj,y⟩ := h i hi
    refine ⟨j,hj,y,?_⟩
    rw [Bins.row,y]
    exact valid i hi
  let P (i : ℕ) := i < Cell.length d → (p.test (e,Filter.row d i,x,cols)).1 = true
  have check (i) (hi : i < Cell.length d) :
      (wanted U (rev,cols) x d i → (p.test (e,Filter.row d i,x,cols)).1 = true) ∧
      (Aggregate.available S x.2 (Cell.label d i) →
       (p.test (e,Filter.row d i,x,cols)).1 = true → wanted U (rev,cols) x d i) ∧
      (p.test (e,Filter.row d i,x,cols)).2 ≤ C := by
    obtain ⟨j,hj,y,z⟩ := rowOk i hi
    have w := v.test j hj z
    rw [y] at w
    exact w
  refine ⟨P,?_,fun i yes hi => (check i hi).1 yes,
    fun i hi allowed hit => (check i hi).2.1 allowed (hit hi)⟩
  constructor
  · intro pos i hi
    obtain ⟨j,hj,y,z⟩ := rowOk 0 pos
    have w := v.cuts j hj z i hi
    rw [owner,y] at w
    exact w
  · intro i hi
    exact ⟨⟨fun y _ => y,fun y => y hi⟩,(check i hi).2.2⟩
  intro i hi j hj eq same
  obtain ⟨a,ha,y,w⟩ := rowOk i hi
  obtain ⟨b,hb,z,u⟩ := rowOk j hj
  have t := v.same _ ha w _ hb u (by rw [owner,owner,y,z]; rfl)
  rw [y,z] at t
  exact ⟨fun h _ => (t eq same).mp (h hi),fun h _ => (t eq same).mpr (h hj)⟩

end GMP.Near.Filter

namespace GMP.Near.Owners

open GMP.Cost
open GMP.Near.Bins (Snapshot Cuts Access owners file)
open GMP.Near.Filter (Descriptor Pack)
open GMP.Near.Aggregate (Message Choice available scope eligible)
open GMP.Near.Short (Columns Menu pos)

variable {E : Type}

structure Aims (U : Menu) (x : Choice) (S : Snapshot E) (v : Short.Tokens)
    (rev : Bool) (cols : Columns) (R P : ℕ → Prop) : Prop where
  copies : ∀ b, Aggregate.copy x b < U.copies
  key : x.2 ≤ S.references
  either : ∀ i, R i →
    U.positive (Aggregate.copy x false) i (pos v i) ∨ U.positive (Aggregate.copy x true) i (pos v i)
  exact : ∀ i, R i → available S x.2 i → (U.choose x rev cols i (pos v i) ↔ P i)

structure Rows (d : Cell.Chart) (g : Graph) (v : Short.Tokens) (R : ℕ → Prop) : Prop where
  labels : ∀ i, Near.contains g d.2.2 i ↔ ∃ j < Cell.length d, Cell.label d j = i
  region : ∀ i < Cell.length d, R (Cell.label d i)
  original : ∀ i < Cell.length d, Cell.raw d i = pos v (Cell.label d i)

variable {s : Header} {p : Pack E} {g : Access E} {rev : Bool} {S : Snapshot E}
  {f : Descriptor} {U : Menu} {x : Choice} {cols : Columns} {m : ℕ} {i : ℕ}
  {y : Bins.Feed} {z : Bins.Depot} {c : Cuts} {e : E} {R P : ℕ → Prop}
  {d : Cell.Chart} {G : Graph} {v : Short.Tokens}

theorem Good.rows (h : Good y z m s) (hu : Cluster.Valid (Near.count y.1.1) i)
    (sm : Near.small y.1.1 i = true) (within : ∀ j, Near.contains y.1.1 i j → R j) :
    Rows (chart s i) y.1.1 y.1.2 R := by
  have a := h.layout.choose_spec.2
  refine ⟨fun _ => a.contains hu sm,?_,fun j hj => a.ranks (a.owner_lt hu) hj⟩
  exact fun j hj => within _ ((a.contains hu sm).mpr ⟨j,hj,rfl⟩)

theorem Rows.either (h : Rows d G v R) (a : Aims U x S v rev cols R P) :
    Filter.Either U x d := by
  intro j hj
  unfold Filter.permits
  rw [h.original _ hj]
  exact a.either _ (h.region _ hj)

def objective (d : Cell.Chart) (U : Menu) (x : Choice) (S : Snapshot E) (rev : Bool)
    (cols : Columns) :=
  (Filter.profile d S x.2 (Filter.wanted U (rev,cols) x d)).globalHit

theorem Rows.hit (h : Rows d G v R) (a : Aims U x S v rev cols R P) :
    objective d U x S rev cols = scope G (eligible S x.2 P) d.2.2 := by
  funext j
  apply propext
  have check (l) (hl : l < Cell.length d) (ok : available S x.2 (Cell.label d l)) :
      Filter.wanted U (rev,cols) x d l ↔ P (Cell.label d l) := by
    change U.choose x rev cols (Cell.label d l) (Cell.raw d l) ↔ _
    rw [h.original _ hl]
    exact a.exact _ (h.region _ hl) ok
  constructor
  · rintro ⟨l,hl,eq,active,color,yes⟩
    change Cell.label d l = j at eq
    subst j
    exact ⟨(h.labels _).mpr ⟨_,hl,rfl⟩,(check _ hl ⟨active,color⟩).mp yes,active,color⟩
  rintro ⟨inside,yes,ok⟩
  obtain ⟨l,hl,rfl⟩ := (h.labels _).mp inside
  exact ⟨l,hl,rfl,ok.1,ok.2,(check _ hl ok).mpr yes⟩

end GMP.Near.Owners

namespace GMP.Near.Owners

open GMP.Cost
open GMP.Near.Bins (Snapshot Cuts Access owners file)
open GMP.Near.Filter (Descriptor Pack)
open GMP.Near.Aggregate (Message Choice available scope eligible)
open GMP.Near.Short (Columns Menu pos)

variable {E : Type}

structure Context (p : Pack E) (g : Access E) (rev : Bool) (a : Account)
    (y : Bins.Feed) (z : Bins.Depot) (m : ℕ) (U : Menu) (c : Cuts) (S : Snapshot E)
    (f : Descriptor) (e : E) (x : Choice) (cols : Columns) (R P : ℕ → Prop) : Prop where
  paid : Paid p g rev a.r
  good : Good y z m a.s
  aims : Aims U x S y.1.2 rev cols R P
  names : Bins.Honors (z,c) S g
  ordered : Short.Ordered U z c
  valid : S.valid e
  coded : Filter.Encoded p S (file z) f a.C
  use : Filter.Clipped p (file z) f U x rev cols e a.C R S

variable {a : Account} {p : Pack E} {g : Access E} {rev : Bool} {S : Snapshot E}
  {f : Descriptor} {U : Menu} {x : Choice} {cols : Columns} {m : ℕ} {i : ℕ}
  {y : Bins.Feed} {z : Bins.Depot} {c : Cuts} {e : E} {R P : ℕ → Prop}
  {t : Tile}

theorem Context.request (h : Context p g rev a y z m U c S f e x cols R P)
    (hi : i < a.s.1) (rows : Rows (chart a.s i) y.1.1 y.1.2 R)
    (test : a.awake f c S i t) :
    Filter.Job p g rev (chart a.s i) c (mask t) x cols e S f
      (Filter.wanted U (rev,cols) x (chart a.s i)) a.C := by
  have list := h.good.listed hi
  exact ⟨list.encoding h.coded h.valid,h.use.demand list rows.region,
    list.inference (h.good.entry hi) h.ordered h.aims.copies (rows.either h.aims) _,
    test.cold,list.checked h.names h.valid h.aims.key _ _⟩

def Reply (a : Account) (f : Descriptor) (c : Cuts) (S : Snapshot E) (i : ℕ)
    (G : Graph) (x : Choice) (P : ℕ → Prop) (t : Tile) (v : Run (Tile × ℕ)) :=
  a.awake f c S i v.1.1 ∧ Union.Result (scope G (eligible S x.2 P) i) v.1.2 ∧
    v.2+a.ready i v.1.1 ≤ a.ready i t+a.r.consult a.key

theorem convert (rows : Rows (chart a.s i) y.1.1 y.1.2 R)
    (aims : Aims U x S y.1.2 rev cols R P) {v : Run (Tile × ℕ)}
    (done : Done (chart a.s i) c S f a.left a.right a.factor
      (a.r.consult a.key) t x.2 (Filter.wanted U (rev,cols) x (chart a.s i)) v) :
    Reply a f c S i y.1.1 x P t v := by
  obtain ⟨ok,ans,pay⟩ := done
  have result : Union.Result (objective (chart a.s i) U x S rev cols) v.1.2 := ans
  rw [rows.hit aims] at result
  exact ⟨ok,result,pay⟩

theorem Context.reply (h : Context p g rev a y z m U c S f e x cols R P)
    (hi : i < a.s.1) (rows : Rows (chart a.s i) y.1.1 y.1.2 R)
    (test : a.awake f c S i t) :
    Reply a f c S i y.1.1 x P t (ask p rev g ((chart a.s i,x,cols,e),t)) :=
  convert (t := t) rows h.aims
    (ask_spec h.paid.queries (h.paid.lookup a.key) (h.request hi rows test) test)

end GMP.Near.Owners

/-!
# Correctness of a short-list dispatch
-/

namespace GMP.Near.Owners

open GMP.Cost
open GMP.Near.Bins (Snapshot Cuts Access owners file)
open GMP.Near.Filter (Descriptor Pack)
open GMP.Near.Aggregate (Message Choice available scope eligible)
open GMP.Near.Short (Columns Menu pos)

variable {E : Type} {a : Account} {p : Pack E} {g : Access E} {rev : Bool} {S : Snapshot E}
  {f : Descriptor} {U : Menu} {x : Choice} {cols : Columns} {m : ℕ} {i : ℕ}
  {y : Bins.Feed} {z : Bins.Depot} {c : Cuts} {e : E} {R P : ℕ → Prop}
  {v : Data} {k : ℕ} {s : Source k} {q : Near.Row k}

theorem dispatch (hi : i < a.s.1) (h : a.Running f c S v) (b : Bool)
    (read : Window.Act (Prompt E) ℕ)
    (respond : ∀ t, a.awake f c S i t →
      Reply a f c S i y.1.1 x P t (read ((chart a.s i,x,cols,e),t))) :
    let w := lookup read ((((x,cols),e),i,b),v)
    a.Running f c S w.1.1 ∧ Union.Result (scope y.1.1 (eligible S x.2 P) i) w.1.2 ∧
      w.2+a.bank w.1.1 ≤ a.bank v+a.fee := by
  rcases v with ⟨s,w⟩
  have eq : s = a.s := h.1
  subst s
  have pay := h.2.work hi read (chart a.s i,x,cols,e)
    (Q := a.awake f c S) (B := a.ready) (C := a.ready)
    (fun _ _ _ _ t => t) (fun _ _ _ => rfl) (a.r.consult a.key)
    (Union.Result (scope y.1.1 (eligible S x.2 P) i)) respond
  exact ⟨⟨rfl,pay.1⟩,pay.2⟩


theorem service {l : Catalog.Local E ℕ Data Data Columns}
    (read : Window.Act (Prompt E) ℕ) (eq : l.small.call = lookup read)
    (ok : Good y z m a.s)
    (respond : ∀ i, Cluster.Valid (Near.count y.1.1) i → Near.small y.1.1 i = true →
      Catalog.Within s q y.1.1 i → ∀ t, a.awake f c S i t →
      Reply a f c S i y.1.1 x P t (read ((chart a.s i,x,cols,e),t))) :
    Catalog.Direct l (a.ledger f) U c S e cols x s q y.1.1 P := by
  intro r valid sm within v old
  rw [eq]
  have hi := (ok.layout.choose_spec.2.owner_lt valid).trans_eq ok.count.symm
  exact dispatch (a := a) (y := y) (v := v) (f := f) (c := c) (S := S)
    (e := e) (x := x) (cols := cols) (P := P)
    hi old r.2 read (respond _ valid sm within)

theorem Context.direct (h : Context p g rev a y z m U c S f e x cols R P)
    (region : ∀ i < s.2.2.size, (Near.row s i).1 = q.1 → R i) :
    Catalog.Direct (catalog p rev g) (a.ledger f) U c S e cols x s q y.1.1 P := by
  apply service (y := y) (z := z) (a := a) (m := m) (ask p rev g) rfl h.good
  intro i valid sm within t ht
  have hi := (h.good.layout.choose_spec.2.owner_lt valid).trans_eq h.good.count.symm
  have rows := h.good.rows valid sm (R := R) (fun _ inside =>
    region _ (within _ inside).1 (within _ inside).2)
  exact h.reply hi rows ht

def inside (s : Source k) (q : Near.Row k) (i : ℕ) :=
  i < s.2.2.size ∧ (Near.row s i).1 = q.1

theorem aims {d : Bool} {v : Short.Tokens}
    (exact : Short.Exact d s q v rev cols) (yes : Short.Matches d s q v U S x P)
    (pair : ∀ i, inside s q i → U.positive (Aggregate.copy x false) i (pos v i) ∨
      U.positive (Aggregate.copy x true) i (pos v i)) :
    Aims U x S v rev cols (inside s q) P :=
  ⟨yes.valid,yes.ref,pair,fun _ h => yes.small exact _ h.1 h.2⟩

end GMP.Near.Owners

/-!
# Using a common setup bound in all calls

The ledger's descriptor for the temporary dictionary can be
replaced freely while all the owners are dormant.
-/

namespace GMP.Near.Owners

open GMP.Near.Bins (Snapshot Cuts Access owners file Feed Depot)
open GMP.Near.Filter (Descriptor Pack)
open GMP.Near.Aggregate (Message Choice available scope eligible)
open GMP.Near.Short (Columns Menu pos)

variable {E : Type}

structure Rates where
  book : Book
  setup : ℕ

structure Bounds (p : Pack E) (g : Access E) (rev : Bool) (r : Rates) : Prop where
  paid : Paid p g rev r.book
  origin : ∀ C m y z,
    Bins.Stock z → Bins.Records y (file z) →
    (∃ b ≤ m, ∃ d, Layout y.1.1 y.1.2.size d b) →
    Built E y z m r.setup r.book C (setup (m,y.1.1,z))

theorem uniform_bounds (p : Pack E) (g : Access E) (rev : Bool) :
    ∃ r, Bounds p g rev r := by
  obtain ⟨b,h⟩ := book p g rev
  obtain ⟨J,build⟩ := setup_spec (p := p) (g := g) (rev := rev)
  exact ⟨⟨b,J⟩,h,build h⟩

variable {r : Rates} {p : Pack E} {g : Access E} {rev : Bool} {S : Snapshot E}
  {f : Descriptor} {U : Menu} {x : Choice} {cols : Columns} {m : ℕ} {i : ℕ}
  {y : Feed} {z : Depot} {c : Cuts} {e : E} {R P : ℕ → Prop}
  {v : Data} {k : ℕ} {s : Source k} {q : Near.Row k}

def openingCost (r : Rates) (C m : ℕ) (z : Depot) := setupPrice r.setup r.book C m z

theorem Bounds.loaded (b : Bounds p g rev r) (stock : Bins.Stock z)
    (records : Bins.Records y (file z)) (le : ∃ u ≤ m, ∃ d, Layout y.1.1 y.1.2.size d u)
    (C : ℕ) (f : Descriptor) :
    ∃ t, Good y z m t ∧ Catalog.Loaded (catalog p rev g) m y.1.1 z
      ((Account.mk t r.book C).ledger f) (openingCost r C m z) := by
  obtain ⟨good,valid,time⟩ := b.origin C m y z stock records le
  exact ⟨_,good,valid,time⟩

variable {a : Account} {N : Bins.Network} {d : Bool} {u : Aggregate.Axes}

def provisionData (r : Rates) (u : Aggregate.Axes) (C m : ℕ) (f : Descriptor)
    (N : Bins.Network) (z : Depot) (b : Catalog.Ledger E Data Data) (P : ℕ) :=
  ∃ t, Good (Aggregate.feed N.g u) z m t ∧
    b = (Account.mk t r.book C).ledger f ∧ P = openingCost r C m z

theorem Bounds.provision {K : ℕ} (b : Bounds p g rev r)
    (ready : Near.Ready s) (axes : Aggregate.Admissible s u) (le : Catalog.extent d s ≤ m)
    (C : ℕ) (f : Descriptor) :
    Catalog.Provision (partitions d k) K s u (catalog p rev g) m
      (provisionData r u C m f) := by
  intro N z formed stock records
  obtain ⟨t,valid,time⟩ := b.loaded stock records
    ⟨_,le,Catalog.threshold formed ready axes⟩ C f
  exact ⟨_,_,⟨t,valid,rfl,rfl⟩,time⟩

theorem retag {p' : Method k} {w : Catalog.Resident p' E Data}
    (old : Catalog.Staged p' s N z (a.ledger f) S c w) (f' : Descriptor) :
    Catalog.Staged p' s N z (a.ledger f') S c w := by
  exact ⟨old.base,old.graph,old.home,old.ready,old.stored⟩

end GMP.Near.Owners
