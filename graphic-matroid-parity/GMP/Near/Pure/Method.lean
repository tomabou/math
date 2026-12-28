import GMP.Near.Partitions
import GMP.Near.Catalog.Extent
import GMP.Near.Aggregate

/-!
# Rectangle ownership of registrations

Only one isolated address is shared across rectangles. Disabled
registration slots point at address one. No public reply reaches
this address. All other addresses carry a single rectangle name.
-/

namespace GMP.Near.Pure

open GMP.Cluster GMP.Near.Partition GMP.Near.Visit GMP.Near.Codec GMP.Near.Route

variable {k i j r t : ℕ} {z : Both k} {f : Bool} {g : Graph} {u : Typed.Vertex}

theorem unused_root (x : Frame) : Typed.root x unused = 1 := by
  simp [Typed.root,Typed.position,Typed.ordinal,unused,Route.full]

theorem column (h : StoredBoth f z) (hi : i < secondSize k z.1)
    (on : (atStop f z i).2.1 = true) :
    (z.2.entry i).1.1 = source z.x f (z.1.2.entry (i/z.1.L)) (atStop f z i).1 := by
  rw [h.owner hi]
  change channel (atStop f z i) = _
  rw [channel,ite_eq_left on]
  exact (h.first.scan hi).list_eq

theorem common (h : StoredBoth f z) (hi : i < secondSize k z.1)
    (hj : j < secondSize k z.1) (ne : u ≠ unused)
    (a : Land f z i u) (b : Land f z j u) :
    (Near.row z.1.1.1 (i/z.1.L)).1 = (Near.row z.1.1.1 (j/z.1.L)).1 := by
  rw [← h.first.owner (Respond.row_lt hi),← h.first.owner (Respond.row_lt hj)]
  have s := h.first.scan hi
  have t := h.first.scan hj
  rcases a.resolve_left ne with ⟨l,eq⟩|⟨l,_,x⟩ <;>
    rcases b.resolve_left ne with ⟨r,eq'⟩|⟨r,_,y⟩
  · have e := congrArg Prod.fst (eq.symm.trans eq')
    have name : Route.name z.x (Visit.cell z.x (atStop f z i).1) =
        (z.1.2.entry (i/z.1.L)).1.1 := (s.direct.mp l).1.1.2.2.2.2
    rw [← name,show Visit.cell z.x (atStop f z i).1 = Visit.cell z.x (atStop f z j).1 from e]
    exact (t.direct.mp r).1.1.2.2.2.2
  · have le := offer_range y (h.loaded hj) h.built.sound
    rw [eq] at le
    exact (by decide : ¬33 ≤ 32) le |>.elim
  · have le := offer_range x (h.loaded hi) h.built.sound
    rw [eq'] at le
    exact (by decide : ¬33 ≤ 32) le |>.elim
  have same := (x.descriptor (h.loaded hi) h.built.sound).2.1.symm.trans
    (y.descriptor (h.loaded hj) h.built.sound).2.1
  rw [column h hi l,column h hj r] at same
  exact ((s.normal.mp l).1.1.2.complete (t.normal.mp r).1.1.2
    (code_lt ..) (code_lt ..) same).1

def Rectangle (s : Source k) (g : Graph) :=
  ∀ i < g.2.2.size, ∀ j < g.2.2.size, (registration g i).1 = (registration g j).1 →
    (Near.row s (registration g i).2).1 = (Near.row s (registration g j).2).1

theorem region (h : PhysicalGraph f z g)
    (hr : r < g.2.2.size) (ht : t < g.2.2.size)
    (same : (registration g r).1 = (registration g t).1) (live : (registration g r).1 ≠ 1) :
    (Near.row z.1.1.1 (registration g r).2).1 = (Near.row z.1.1.1 (registration g t).2).1 := by
  obtain ⟨u,hi,a,read⟩ := h.slots.locate r hr
  obtain ⟨hj,b,eq⟩ := h.at_address (a.fit h.data hi) ht (same.symm.trans (congrArg Prod.fst read))
  have ne : u ≠ unused := by
    rintro rfl
    exact live ((congrArg Prod.fst read).trans (unused_root _))
  rw [read,eq]
  exact common h.data hi hj ne a b

end GMP.Near.Pure

namespace GMP.Near.Pure

open GMP.Cluster GMP.Cost GMP.Near.Partition GMP.Near.Respond GMP.Near.Route
open GMP.Queries.Digit

def Avoid (g : Graph) (a : Reply) := ∀ i b, issued a i b → ¬ reaches g i 1

variable {k i j r : ℕ} {z : Both k} {f : Bool} {g : Graph} {u : Typed.Vertex}
    {v : Respond.Data k} {out : Reply}

theorem avoids (a : Respond.Match f z g v out) : Avoid g out := by
  intro i b pos reach
  obtain ⟨j,hj,u,rfl,seen⟩ := a.sent.decode pos
  rw [a.y,← unused_root z.y] at reach
  have walk := (a.graph.model.exact a.graph.data.built.sound.toReady
    (a.fit hj seen) a.graph.data.empty_fit.1).mp reach
  have eq : u = unused := Respond.absent a.graph.data.built.sound.toReady _ _ _ rfl walk.swap
  subst u
  rcases seen with impossible|⟨_,impossible⟩|⟨on,t,ht,c,o,_⟩
  · contradiction
  · exact (by decide : ¬0 = 33) (congrArg (fun z : Typed.Vertex => z.2.1) impossible)
  rw [a.y] at o
  have good := (o.descriptor (a.right hj ht on) a.graph.data.built.sound).1
  exact Nat.lt_irrefl 0 (good.positive a.graph.data.built.sound.toReady)

theorem run {w : Cascade.Directory.State} {q : Near.Row k}
    (h : Indexed f z g w) (legal : Legal z.1.1.1.1.1 z.1.1.R q) :
    Avoid g (answer Bit f k (problem z w q)).1 := by
  obtain ⟨_,read⟩ := read_spec Bit f k
  obtain ⟨_,send⟩ := reply_spec Bit f k
  let x := problem z w q
  let v := (x,(Respond.read Bit f k x).1)
  have m : Respond.Match f z g v (reply Bit f k v).1 :=
    ⟨h.toPhysicalGraph,rfl,(read _ _ _ (valid_problem h legal)).1,(send v).1⟩
  simp only [answer,Fixed.pass,Cost.bind]
  exact avoids m

structure PureSlots (s : Source k) (g : Graph) : Prop where
  consistent : ∀ i < g.2.2.size, ∀ j < g.2.2.size,
    (registration g i).1 = (registration g j).1 → (registration g i).1 ≠ 1 →
    (Near.row s (registration g i).2).1 = (Near.row s (registration g j).2).1

structure Private (p : Method k) : Prop where
  spec : ∀ s, Near.Ready s →
    let r := (p.build s).1
    PureSlots s r.1 ∧ ∀ q, Near.Legal s.1.1 s.1.2.1 q → Avoid r.1 (p.ask ((s,r.2),q)).1

theorem isolated (f : Bool) (k : ℕ) : Private (partitions f k) := by
  obtain ⟨_,build⟩ := Partition.build_spec Bit f k
  refine ⟨?_⟩
  intro s ready
  obtain ⟨h,_⟩ := build s ready
  exact ⟨⟨fun _ hi _ hj => region h.toPhysicalGraph hi hj⟩,fun _ ok => run h ok⟩

end GMP.Near.Pure

/-!
# A linear pass over unused slots

Give the isolated slots a common row name. If no row exists the
registration array is empty, so the assignment is never evaluated.
-/

namespace GMP.Near.Pure

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Pair := ℕ × ℕ
abbrev Head := Array Pair × Array Bool

def clean (x : Pair) : Pair := (x.1,if x.1 = 1 then 0 else x.2)
def replace (x : Graph × ℕ) := clean (registration x.1 x.2)
def countFormula : Formula Bit (fun g : Graph => g.2.2.size) := by fixed_formula
def replaceFormula : Formula Bit replace := by fixed_formula

def normalize (g : Graph) := keep g.1 (keep g.2.1 (table countFormula replaceFormula (0,0) g))

theorem checkedNormalize : Checked Bit normalize := by
  have m : Move Bit (fun v : Graph × Array Pair => (v.1.1,v.1.2.1,v.2)) := by certify_cost
  exact .output (checkedTable countFormula replaceFormula (0,0)) m

structure FixedGraph (g h : Graph) : Prop where
  adj : h.1 = g.1
  flags : h.2.1 = g.2.1
  size : h.2.2.size = g.2.2.size
  read : ∀ i < g.2.2.size, registration h i = clean (registration g i)

theorem bound : ∃ A, ∀ g, FixedGraph g (normalize g).1 ∧
    (normalize g).2 ≤ A*(g.2.2.size+1) := by
  obtain ⟨A,a⟩ := table_spec countFormula replaceFormula (0,0)
  refine ⟨A,?_⟩
  intro g
  obtain ⟨ok,time⟩ := a g
  exact ⟨⟨rfl,rfl,ok.size,fun i hi => congrArg (fun y => Option.getD y (0,0)) (ok.cell i hi)⟩,time⟩

variable {g h : Graph} {u i M H B k : ℕ} {s : Source k}

theorem FixedGraph.rect (a : FixedGraph g h) (z : PureSlots s g) : Rectangle s h := by
  intro i hi j hj eq
  rw [a.size] at hi hj
  rw [a.read i hi,a.read j hj] at eq ⊢
  change (registration g i).1 = (registration g j).1 at eq
  by_cases null : (registration g i).1 = 1
  · have other := eq.symm.trans null
    simp [clean,null,other]
  have other : (registration g j).1 ≠ 1 := mt (eq.trans ·) null
  simpa [clean,null,other] using z.consistent i hi j hj eq null

theorem FixedGraph.length (a : FixedGraph g h) (u : ℕ) : Near.length h u = Near.length g u := by
  rw [Near.length,Near.length,a.size]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  rw [a.read _ (Finset.mem_range.mp hi)]
  rfl

theorem FixedGraph.layout (a : FixedGraph g h) (old : Layout g M H B) : Layout h M H B := by
  have same : count h = count g := by rw [count,count,a.adj]
  refine ⟨by rw [a.adj,same,old.size],by rw [a.flags,a.adj,old.flags],
    by rw [children,a.adj]; exact old.null,?_,?_,?_,?_⟩
  · intro i hi
    rw [a.size] at hi
    rw [same,a.read i hi]
    obtain ⟨x,y⟩ := old.indices i hi
    exact ⟨x,by unfold clean; simp only; split <;> omega⟩
  · intro u hu sm
    rw [same] at hu
    rw [small,a.flags] at sm
    rw [a.length,children,a.adj]
    exact old.direct u hu sm
  · simpa only [same,arc,children,a.adj,small,a.flags] using old.targets
  simpa only [same,arc,children,a.adj] using old.height

end GMP.Near.Pure

namespace GMP.Near.Pure

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {k M H B u v i : ℕ} {s : Source k} {g h : Graph} {p : Method k}
  {q : Row k} {f : Bool} {r : Reply}

theorem FixedGraph.member (a : FixedGraph g h) (ne : u ≠ 1) :
    Near.member h u i ↔ Near.member g u i := by
  unfold Near.member
  rw [a.size]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  rw [a.read _ hj]
  by_cases null : (registration g j).1 = 1
  · simp [clean,null,Prod.ext_iff,ne.symm]
  simp [clean,null]

theorem FixedGraph.reaches (a : FixedGraph g h) : Near.reaches h = Near.reaches g := by
  unfold Near.reaches arc children
  rw [a.adj]

theorem FixedGraph.contains (a : FixedGraph g h) (ne : ¬Near.reaches g u 1) :
    Near.contains h u i ↔ Near.contains g u i := by
  unfold Near.contains
  rw [a.reaches]
  exact exists_congr (fun v => and_congr_right (fun t => a.member (by rintro rfl; exact ne t)))

theorem FixedGraph.answer (a : FixedGraph g h) (old : Answer f s g q r) (off : Avoid g r) :
    Answer f s h q r := by
  refine ⟨fun u b seen => ?_,?_,?_⟩
  · rw [count,a.adj]
    exact old.valid u b seen
  · intro j hj region
    obtain ⟨u,b,seen,ok⟩ := old.covers j hj region
    exact ⟨u,b,seen,(a.contains (off _ _ seen)).mpr ok⟩
  intro u b seen j ok
  rw [small,a.flags]
  exact old.sound u b seen j ((a.contains (off _ _ seen)).mp ok)

variable {X : Type}

def cleanState (x : Graph × X) :=
  let z := normalize x.1
  ((z.1,x.2),z.2)

theorem checkedState : Checked Bit (cleanState (X := X)) :=
  .output (.input .swap (.frame checkedNormalize)) .swap

def pack (p : Method k) (s : Source k) := Cost.bind (p.build s) cleanState

theorem checkedPack (p : Method k) : Checked Bit (fun s => keep s (pack p s)) :=
  .pipe p.checkedBuild (.frame checkedState)

def method (p : Method k) : Method k :=
  ⟨p.State,pack p,p.ask,checkedPack p,p.checkedAsk⟩

theorem pure (h : Private p) (ready : Near.Ready s) :
    Rectangle s ((method p).build s).1.1 := by
  obtain ⟨_,a⟩ := bound
  exact (a _).1.rect (h.spec s ready).1

theorem sized (h : Layout (p.build s).1.1 M H B) :
    Layout ((method p).build s).1.1 M H B := by
  obtain ⟨_,a⟩ := bound
  exact (a _).1.layout h

end GMP.Near.Pure

/-!
# A rectangle-preserving method with the same asymptotic bounds
-/

namespace GMP.Near.Pure

open GMP.Cost
open GMP.Near.Bins (Network)
open GMP.Near.Aggregate (Formed)

variable {k H B H' B' M C : ℕ} {s : Source k} {g : Graph} {p : Method k}
  {q : Row k} {f : Bool} {r : Reply} {a : Aggregate.Axes} {N : Network}

theorem enlarge (h : Layout g M H B) (hi : H ≤ H') (le : B ≤ B') : Layout g M H' B' := by
  obtain ⟨d,limit,step⟩ := h.height
  exact ⟨h.size,h.flags,h.null,h.indices,fun i v sm =>
    ⟨(h.direct i v sm).1,(h.direct i v sm).2.trans le⟩,h.targets,
    d,fun i v => (limit i v).trans hi,step⟩

def overhead (A C : ℕ) := C+A*(C+1)+1

theorem charge {x y N L M w A : ℕ} (m : M*w < N) (count : L ≤ C*M*w)
    (base : x ≤ C*N) (time : y ≤ A*(L+1)) : x+y+1 ≤ overhead A C*N := by
  have rows : L+1 ≤ (C+1)*N := by
    rw [Nat.mul_assoc] at count
    rw [Nat.succ_mul]
    have := count.trans (Nat.mul_le_mul_left C m.le)
    omega
  have fee := time.trans (Nat.mul_le_mul_left A rows)
  rw [overhead,Nat.add_mul,Nat.add_mul,one_mul,Nat.mul_assoc A]
  omega

theorem correct (h : Near.Correct f p C) (off : Private p) :
    ∃ C', Near.Correct f (method p) C' := by
  obtain ⟨A,norm⟩ := bound
  have le : C ≤ overhead A C := by unfold overhead; omega
  refine ⟨_,h.positive.trans_le le,?_⟩
  intro s ready
  obtain ⟨layout,count,reg,work,answer⟩ := h.result s ready
  obtain ⟨fix,time⟩ := norm (p.build s).1.1
  have eq : Near.count (normalize (p.build s).1.1).1 = Near.count (p.build s).1.1 := by
    rw [Near.count,fix.adj]; rfl
  refine ⟨enlarge (fix.layout layout) (Nat.mul_le_mul_right _ le) (Nat.mul_le_mul_right _ le),
    ?_,?_,?_,?_⟩
  · exact eq.trans_le (count.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)))
  · exact fix.size.trans_le (reg.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)))
  · change (p.build s).2+(normalize (p.build s).1.1).2+1 ≤ overhead A C*
      (s.1.1+s.2.2.size*Near.width s.1.1+Near.count (normalize (p.build s).1.1).1+s.1.2.1+1)
    rw [eq]
    exact charge (by omega) reg work time
  intro q ok
  obtain ⟨a,l,w⟩ := answer q ok
  exact ⟨fix.answer a ((off.spec s ready).2 q ok),l.trans (Nat.mul_le_mul_right _ le),
    w.trans (Nat.mul_le_mul_right _ le)⟩

def graph (f : Bool) (k : ℕ) := method (partitions f k)

theorem graph_correct (f : Bool) (k : ℕ) : ∃ C, Near.Correct f (graph f k) C := by
  obtain ⟨_,c⟩ := partitions_correct f k
  exact correct c (isolated f k)

theorem threshold (data : Formed (graph f k) C s a N)
    (ready : Near.Ready s) (ok : Aggregate.Admissible s a) :
    ∃ d, Near.Layout N.g a.1.size d (Catalog.extent f s) := by
  rw [ok.size,data.graph]
  obtain ⟨d,h⟩ := Catalog.physical f ready
  exact ⟨d,sized h⟩

theorem homogeneous (data : Formed (graph f k) C s a N) (ready : Near.Ready s) :
    Rectangle s N.g := by
  rw [data.graph]
  exact pure (isolated f k) ready

end GMP.Near.Pure
