import GMP.Near.Filter.Hits
import GMP.Near.Tiny.Check

/-!
# Query correctness in the scalar comparison model
-/

namespace GMP.Near.Filter

open GMP.Near.Reps
open GMP.Near.Index (Plan)

variable {E : Type} {v : Ticket E} {u : Plan} {rev : Bool} {c : Bins.Cuts}
  {P : ℕ → Prop} {p : Pack E} {C A B M N : ℕ} {f : Descriptor}

def first (p : Pack E) (rev : Bool) : Index.Query (Ticket E) :=
  ⟨edgeCuts E rev,Inspect.observer p rev false⟩

def second (p : Pack E) (rev : Bool) : Index.Query (Ticket E) :=
  ⟨Bounds.reader p rev,Inspect.observer p rev true⟩

structure Timed (E : Type) (rev : Bool) (A B M N : ℕ) : Prop where
  edge : ∀ z : Ticket E,
    (edgeCuts E rev).Returns z edgeSize (edgeBound (issue rev z) (excluded z)) A
  rep : Bounds.Cap E rev B
  edgeInspect : Inspect.Bounded E rev false M
  repInspect : Inspect.Bounded E rev true N

theorem timed (E : Type) (rev : Bool) : ∃ A B M N, Timed E rev A B M N := by
  obtain ⟨A,h⟩ := edgeCuts_spec E rev
  obtain ⟨B,k⟩ := Bounds.cap E rev
  obtain ⟨M,y⟩ := Inspect.bounded E rev false
  obtain ⟨N,z⟩ := Inspect.bounded E rev true
  exact ⟨A,B,M,N,h,k,y,z⟩

theorem Timed.first (m : Timed E rev A B M N)
    (d : Demand p (site v) (user v) f (issue rev v) (choice v) P C)
    {Q : ℕ → Prop} (h : Inference (site v) c (parity (site v) (issue rev v)) Q)
    (cover : ∀ i, Q i → P i)
    (a : AllCold (site v) c (Inspect.mask v))
    (size : u.dim.k = edgeSize)
    (reads : Index.Reads (Inspect.observer p rev false) u (Inspect.fee C M)) :
    (Filter.first p rev).Law (site v) v.2 (permanent (site v) u (Free (site v) c)) v
      (Index.edgeRule (site v) v.2 (excluded v) (parity (site v) (issue rev v)) P)
      A (Inspect.fee C M) := by
  refine ⟨reads,Inspect.edge_observer m.edgeInspect d h cover a u,edgeBound (issue rev v) (excluded v),
    ?_,?_⟩
  · exact (show u.dim.k = edgeSize from size) ▸ m.edge v
  intro w z _ _ eq
  obtain ⟨⟨l,y⟩,⟨r,t⟩⟩ := edges size eq
  exact and_congr l (and_congr r (by rw [y,t]))

theorem Timed.second (m : Timed E rev A B M N)
    (d : Demand p (site v) (user v) f (issue rev v) (choice v) P C)
    (size : u.dim.k = repSize p.k)
    (reads : Index.Reads (Inspect.observer p rev true) u (Inspect.fee C N)) :
    (Filter.second p rev).Law (site v) v.2 (transient (site v) u f) v
      (Index.repRule (site v) v.2 (excluded v) P) (Bounds.fee C B) (Inspect.fee C N) := by
  refine ⟨reads,Inspect.rep_observer m.repInspect d u,
    repBound (issue rev v) (excluded v) (Bounds.bounds p rev v),?_,?_⟩
  · exact (show u.dim.k = repSize p.k from size) ▸ Bounds.returns m.rep d
  intro w z gw gz eq
  obtain ⟨⟨l,y⟩,t⟩ := reps size eq
  have pos : 0 < Cell.length (site v) := Nat.zero_lt_of_lt gw.2.1.1
  rw [Bounds.bounds,ite_eq_left pos] at t
  have iff := d.same _ gw.2.1.1 _ gz.2.1.1 y t
  exact and_congr l iff

end GMP.Near.Filter

namespace GMP.Near.Filter

open GMP.Cost GMP.Near.Reps
open GMP.Near.Index (Plan)

variable {E : Type} {l u : Plan} {rev : Bool} {c : Bins.Cuts} {d : Cell.Chart}
  {P : ℕ → Prop} {p : Pack E} {C A B M N : ℕ} {f : Descriptor}
  {e : E} {x : Aggregate.Choice} {cols : Short.Columns} {s : Sparse}

def state (d : Cell.Chart) (s : Sparse) (x : Aggregate.Choice) (cols : Short.Columns) (e : E)
    : Scene E := ((d,s,x,cols),e)

structure Reads (p : Pack E) (rev : Bool) (l u : Plan) (C M N : ℕ) : Prop where
  edge : l.dim.k = edgeSize
  rep : u.dim.k = repSize p.k
  records : Index.Reads (Inspect.observer p rev false) l (Inspect.fee C M)
  roots : Index.Reads (Inspect.observer p rev true) u (Inspect.fee C N)

theorem Timed.queries (m : Timed E rev A B M N) (r : Reads p rev l u C M N)
    (req : Demand p d e f (rev,cols) x P C)
    {Q : ℕ → Prop} (num : Inference d c (parity d (rev,cols)) Q)
    (cover : ∀ i, Q i → P i)
    (a : AllCold d c s) :
    Index.Search.Law (Filter.first p rev) (Filter.second p rev) d c
      (permanent d l (Free d c)) (transient d u f) (state d s x cols e)
      (parity d (rev,cols)) Q P A (Bounds.fee C B) (Inspect.fee C M) (Inspect.fee C N) := by
  refine ⟨num,cover,rfl,rfl,rfl,fun _ => trivial,?_,?_⟩
  · intro palette blocked _
    let v : Ticket E := ((state d s x cols e,blocked),palette)
    exact m.first (v := v) req num cover a r.edge r.records
  intro palette blocked _
  let v : Ticket E := ((state d s x cols e,blocked),palette)
  exact m.second (v := v) req r.rep r.roots

end GMP.Near.Filter

/-!
# A physical query within one owner
-/

namespace GMP.Near.Filter

open GMP.Cost GMP.Near.Fixed GMP.Queries.Digit
open GMP.Near.Bins (Snapshot Access)
open GMP.Near.Index (Plan)

abbrev Local := Color.State Index.Local

variable {E : Type}

def profile (d : Cell.Chart) (S : Snapshot E) (ref : ℕ) (P : ℕ → Prop) : Color.Profile where
  n := Cell.length d
  h := d.1.1
  name := Cell.label d
  live i := S.active (Cell.label d i)
  tint i := S.color (Cell.label d i)
  permits t := ref = 0 ∨ t ≠ S.key ref
  accepts := P

def metadata (a : Access E) (v : Scene E × ℕ) : Color.Metadata :=
  let label := Cell.label v.1.1.1 v.2
  (label,Bins.alive a (v.1.2,label),Tiny.permits a (v.1.2,label,v.1.1.2.2.1.2))

def metadataFormula (a : Access E) : Formula Bit (metadata a) := by
  fixed_formula [Bins.aliveFormula a,Tiny.permitFormula a]

def size (v : Scene E) := (Cell.length v.1.1,v.1.1.1.1)
def sizeFormula : Formula Bit (size (E := E)) := by fixed_formula

def collector (p : Pack E) : Reps.Sink (Scene E) Index.Duo :=
  Index.pair (Index.one (edgeWriter (scene E)) false)
    (Index.one (Insert.writer basis p) true)

def engine (p : Pack E) (rev : Bool) (a : Access E) : Color.Engine (Scene E) Index.Local where
  brush := Reps.Brush.make (scene E) (collector p)
  search := Index.Search.run (first p rev) (second p rev)
  checked := Index.Search.checked _ _
  sizes := size
  dims := sizeFormula
  inspect := metadata a
  read := metadataFormula a

variable {a : Access E} {d : Cell.Chart} {c : Bins.Cuts} {e : E} {S : Snapshot E}
  {P : ℕ → Prop} {x : Aggregate.Choice} {q : Short.Columns} {m : Sparse} {z : Bins.Depot}

theorem unique (d : Cell.Chart) (S : Snapshot E) (ref : ℕ) (P : ℕ → Prop) :
    (profile d S ref P).Unique := by
  intro i j a b
  have x : i = S.key ref := by_contra fun k => a (Or.inr k)
  have y : j = S.key ref := by_contra fun k => b (Or.inr k)
  exact x.trans y.symm

theorem Listed.checked (v : Listed d (Bins.file z)) (a' : Bins.Honors (z,c) S a)
    (valid : S.valid e) (le : x.2 ≤ S.references) (q : Short.Columns) (m : Sparse)
    (i : ℕ) (hi : i < Cell.length d) :
    let y := metadata a (state d m x q e,i)
    y.1 = Cell.label d i ∧ (y.2.1 = true ↔ S.active (Cell.label d i)) ∧
      (y.2.2 = true ↔ x.2 = 0 ∨ S.color (Cell.label d i) ≠ S.key x.2) := by
  obtain ⟨j,hj,eq⟩ := v i hi
  have same : Bins.row (Bins.file z) j = Cell.label d i :=
    congrArg (fun w : Bins.Row => w.2.1) eq
  have alive := a'.active e valid _ hj
  have color := a'.color e valid _ hj
  rw [same] at alive color
  refine ⟨rfl,alive,?_⟩
  change Tiny.permits a (e,Cell.label d i,x.2) = true ↔ _
  by_cases zero : x.2 = 0
  · simp [Tiny.permits,zero]
  have key := a'.key e valid x.2 (Nat.pos_of_ne_zero zero) le
  simp [Tiny.permits,Prefix.Reader.value,color,key]

theorem raise {X Y : Type} {n A B : ℕ} {g : Color.Brush X Y} {e : X} {R}
    (v : Color.Law n g e R A) (h : A ≤ B) : Color.Law n g e R B := by
  refine ⟨v.trim,?_⟩
  intro s t b r i hi c hc
  obtain ⟨b',a,pay,w⟩ := v.act s t b r i hi c hc
  exact ⟨b',a,pay.trans (Nat.add_le_add_left h _),w⟩

end GMP.Near.Filter

/-!
# Numerical constants of a compiled small-list handler
-/

namespace GMP.Near.Filter

open GMP.Near.Reps GMP.Near.Index

structure Rates where
  edge : ℕ
  feature : ℕ
  push : ℕ
  node : ℕ
  exponent : ℕ
  length : ℕ
  update : ℕ
  firstCut : ℕ
  secondCut : ℕ
  firstCost : ℕ
  secondCost : ℕ
  combine : ℕ
  top : ℕ

structure Tariff (E : Type) (p : Pack E) (a : Bins.Access E) (rev : Bool) (r : Rates) : Prop where
  edge : ∀ e d (u : Index.Plan) V, (scene E).chart e = d → u.dim.k = edgeSize →
    Index.Encodes (edgeWriter (scene E)) d (permanent d u V) e r.edge
  rep : Insert.Bounds basis E r.feature
  grow : Index.Grow.Bounds (Scene E) r.push
  paint : Reps.Brush.Bounds (scene E) Index.Duo r.node r.exponent r.length r.update
  costs : Timed E rev r.firstCut r.secondCut r.firstCost r.secondCost
  search : Index.Search.Bound (Scene E) r.combine
  engine : (Filter.engine p rev a).Bound r.top

variable {E : Type} {p : Pack E} {a : Bins.Access E} {rev : Bool} {r : Rates}
  {C : ℕ} {d : Cell.Chart} {l u : Index.Plan}

theorem tariff (p : Pack E) (a : Bins.Access E) (rev : Bool) :
    ∃ r, Tariff E p a rev r := by
  obtain ⟨i,x⟩ := edgeBounded (scene E)
  obtain ⟨j,y⟩ := Insert.bounded basis E
  obtain ⟨k,z⟩ := Grow.bounded (Scene E)
  obtain ⟨b,c,g,h,w⟩ := Reps.Brush.bounded (scene E) Index.Duo
  obtain ⟨v,m,n,t,price⟩ := timed E rev
  obtain ⟨s,f⟩ := Index.Search.bounded (Scene E)
  obtain ⟨e,o⟩ := (engine p rev a).bounded
  exact ⟨⟨i,j,k,b,c,g,h,v,m,n,t,s,e⟩,x,y,z,w,price,f,o⟩

structure Budget (p : Pack E) (rev : Bool) (r : Rates) (l u : Index.Plan) (C : ℕ) : Prop where
  first : Writes l
  second : Writes u
  lookup : Reads p rev l u C r.firstCost r.secondCost

namespace Rates

def pushCost (r : Rates) (l u : Index.Plan) (C : ℕ) :=
  (Grow.price l r.push r.edge+1)+(Grow.price u r.push (Insert.fee C r.feature)+1)+1

def paintCost (r : Rates) (l u : Index.Plan) (C : ℕ) (v : Cell.Shape) :=
  Reps.Brush.price (r.pushCost l u C) r.node r.exponent r.length r.update v

def collectCost (r : Rates) (l u : Index.Plan) (C : ℕ) :=
  Index.Query.price l r.firstCut+Index.Query.price u (Bounds.fee C r.secondCut)+r.combine+3

def allowance (r : Rates) (l u : Index.Plan) (C : ℕ) (v : Cell.Shape) :=
  r.paintCost l u C v+r.collectCost l u C

def factor (r : Rates) (l u : Index.Plan) (C : ℕ) (v : Cell.Shape) :=
  Color.Engine.scale (r.allowance l u C v) r.top

def fee (r : Rates) (l u : Index.Plan) (C : ℕ) (v : Cell.Shape) :=
  Color.Engine.price (r.allowance l u C v) r.top

end Rates

def ledger (d : Cell.Chart) (c : Bins.Cuts) (f : Descriptor) (l u : Index.Plan) :=
  accounts d c (permanent d l (Free d c)) (transient d u f)

end GMP.Near.Filter

namespace GMP.Near.Filter

open GMP.Near.Reps GMP.Cost
open GMP.Near.Index (Plan)

variable {E : Type} {p : Pack E} {a : Bins.Access E} {rev : Bool} {r : Rates}
  {C : ℕ} {d : Cell.Chart} {l u : Plan} {e : E} {c : Bins.Cuts}
  {m : Sparse} {x : Aggregate.Choice} {cols : Short.Columns} {f : Descriptor}
  {S : Bins.Snapshot E} {P : ℕ → Prop} {z : Bins.Depot}

/-- A provisional predicate may include every stale or forbidden row.
It covers the actual predicate on all rows and agrees with it wherever
the selected name could be returned to the caller. -/
def Support (p : Pack E) (d : Cell.Chart) (e : E) (S : Bins.Snapshot E)
    (f : Descriptor) (q : Query) (x : Aggregate.Choice) (Q : ℕ → Prop) (C : ℕ) :=
  ∃ P, Demand p d e f q x P C ∧ (∀ i, Q i → P i) ∧
    ∀ i < Cell.length d, Aggregate.available S x.2 (Cell.label d i) → P i → Q i

theorem support_exact {q : Query} (h : Demand p d e f q x P C) :
    Support p d e S f q x P C :=
  ⟨P,h,fun _ => id,fun _ _ _ => id⟩

structure Job (p : Pack E) (a : Bins.Access E) (rev : Bool) (d : Cell.Chart)
    (c : Bins.Cuts) (m : Sparse) (x : Aggregate.Choice) (cols : Short.Columns)
    (e : E) (S : Bins.Snapshot E) (f : Descriptor) (P : ℕ → Prop) (C : ℕ) : Prop where
  encodes : Encoding p d e f C
  numerical : Support p d e S f (rev,cols) x P C
  reasoning : Inference d c (parity d (rev,cols)) P
  cold : AllCold d c m
  observe : ∀ i < Cell.length d, let y := metadata a (state d m x cols e,i)
    y.1 = Cell.label d i ∧ (y.2.1 = true ↔ S.active (Cell.label d i)) ∧
      (y.2.2 = true ↔ x.2 = 0 ∨ S.color (Cell.label d i) ≠ S.key x.2)

theorem Job.build {U : Short.Menu} (d' : Cell.Proper d) (h : Listed d (Bins.file z))
    (g : Encoded p S (Bins.file z) f C) (o : Short.Ordered U z c)
    (choices : Either U x d) (m' : AllCold d c m)
    (q : Offered p (Bins.file z) f U x rev cols e C)
    (valid : ∀ b, Aggregate.copy x b < U.copies)
    (access : Bins.Honors (z,c) S a) (ok : S.valid e) (le : x.2 ≤ S.references) :
    Job p a rev d c m x cols e S f (wanted U (rev,cols) x d) C :=
  ⟨h.encoding g ok,support_exact (h.demand q),h.inference d' o valid choices _,m',
    h.checked access ok le cols m⟩

theorem Tariff.push (b : Tariff E p a rev r) (w : Budget p rev r l u C)
    (h : Job p a rev d c m x cols e S f P C) :
    Reps.Law d (collector p) (state d m x cols e) (ledger d c f l u) (r.pushCost l u C) := by
  have left := b.edge (state d m x cols e) d l (Free d c) rfl w.lookup.edge
  have right := Insert.encodes (v := (d,m,x,cols)) b.rep rfl w.lookup.rep h.encodes
  exact Index.pair_law (Index.one_law b.grow left w.first) (Index.one_law b.grow right w.second)
    (fun _ _ => rfl)

theorem localResult_correct {Q : ℕ → Prop} {u : Palette} {y z : ℕ}
    (correct : ∀ i < Cell.length d, Aggregate.available S x.2 (Cell.label d i) → Q i → P i)
    (goal : Index.localResult d u y P Q z) :
    Color.Engine.localResult (profile d S x.2 P) (hue u) y z := by
  unfold Color.Engine.localResult
  unfold Index.localResult at goal
  split
  next h => rw [ite_eq_left h] at goal; exact goal
  next h =>
    rw [ite_eq_right h] at goal
    exact ⟨goal.1,goal.2.1,goal.2.2.1,
      fun alive ok => correct _ goal.1 ⟨alive,ok⟩ goal.2.2.2⟩

theorem Tariff.law (b : Tariff E p a rev r) (w : Budget p rev r l u C)
    (h : Job p a rev d c m x cols e S f P C) :
    (Filter.engine p rev a).Law (profile d S x.2 P) (state d m x cols e)
      (Stored d (ledger d c f l u)) (r.allowance l u C d.1) := by
  have a' := h.reasoning.chart
  have paint := Reps.Brush.law b.paint (d := d) rfl a' (b.push w h)
  refine ⟨a'.room.trans_eq a'.exact,unique d S x.2 P,rfl,
    raise paint (Nat.le_add_right _ _),h.observe,?_⟩
  rintro ⟨p',t,s⟩ i v ok y
  obtain ⟨Q,test,cover,correct⟩ := h.numerical
  have lift := b.costs.queries w.lookup test h.reasoning cover h.cold
  obtain ⟨v',new,paid,eq,goal⟩ := lift.spec b.search ok y
  have bound : Index.Search.price (permanent d l (Free d c)) (transient d u f)
      r.firstCut (Bounds.fee C r.secondCut) r.combine ≤ r.allowance l u C d.1 :=
    Nat.le_add_left (r.collectCost l u C) _
  refine ⟨v',new,paid.trans (Nat.add_le_add_left bound _),congrArg hue eq,?_⟩
  rw [← eq] at goal
  exact localResult_correct correct goal

end GMP.Near.Filter
