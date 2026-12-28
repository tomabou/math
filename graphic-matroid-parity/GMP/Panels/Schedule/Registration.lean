import GMP.Panels.Schedule.Static
import GMP.Queries.Posts.Start

/-!
# One-time registration

Master comparison records and mutable search records start from separate
copies of the color roster. The graph, Euler tour, and word index survive
until the scalar labeling routine has finished.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Queries GMP.Shell.Meta

variable {W R Y : Type}

def ledger (p : Prepared W) : Array Shell.Meta := p.2.1.1.2.2.2

abbrev Rest (W : Type) :=
  FixedStore × (Counts × (Array Tree.Row × Tour.Points) × Trail.Library) × W × Warm

def liftMeta (z : Prepared W × ℕ) : (Rest W × ℕ) × Array Shell.Meta :=
  let p := z.1
  let f := p.2.1.1
  (((p.1,(f.1,f.2.1,f.2.2.1),p.2.1.2,p.2.2),z.2),f.2.2.2)

def dropMeta (z : (Rest W × ℕ) × (Array Shell.Meta × Colors.Store)) :
    Prepared W × ℕ × Colors.Store :=
  let p := z.1.1
  let f := p.2.1
  ((p.1,((f.1,f.2.1,f.2.2,z.2.1),p.2.2.1),p.2.2.2),z.1.2,z.2.2)

/-- The search directory receives a color roster independent from
the roster used by the comparison and commitment code. -/
def enlist (z : Prepared W) : Run (Prepared W × ℕ × Colors.Store) :=
  Cost.bind (Cost.size (ledger z)) fun n =>
  let v := frame Seed.init (liftMeta (z,n))
  (dropMeta v.1,v.2)

theorem enlist_checked : Checked Bit (enlist (W := W)) := by
  have size : Expr Bit (fun z : Prepared W => Cost.size (ledger z)) := by
    unfold ledger
    certify_cost
  have before : Move Bit (liftMeta (W := W)) := by unfold liftMeta; certify_cost
  have after : Move Bit (dropMeta (W := W)) := by unfold dropMeta; certify_cost
  exact Checked.bind size (.output (.input before (.frame Seed.init_checked)) after)

theorem enlist_spec {u : Front (Fin d)} {z : Prepared W} (fit : Seed.Fits (ledger z) u) :
    ∃ l, Colors.Rep u l ∧ (enlist z).1 = (z,d,l) ∧ (enlist z).2 ≤ 9+33*d := by
  obtain ⟨eq,rep,cost⟩ := Seed.init_spec fit
  refine ⟨_,rep,?_,?_⟩
  · unfold ledger at eq
    simp only [enlist,Cost.bind,Cost.size,fit.size,frame,liftMeta,dropMeta,eq]
    rfl
  change 1 + (Seed.init (ledger z)).2 + 1 ≤ _
  omega

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Queries

abbrev Commands (R Y : Type) := (ℕ × Posts.ArrayOf R) × Y
abbrev Marked (W R Y : Type) := Prepared W × Commands R Y
abbrev Declare (W R Y : Type) := Code (Office W) (Marked W R Y)

variable {W R Y : Type} (f : Posts.System R Y) (r : R)

def inject (z : Marked W R Y) : Run (Prepared W × Posts.State f) :=
  Cost.bind (frame enlist (z.2,z.1)) fun v =>
    frame (Posts.start f r) (v.2.1,v.2.2,v.1)

theorem inject_checked (e : Scalar Bit R) :
    Checked Bit (inject (W := W) f r) := by
  have mv : Move Bit (fun v : Commands R Y × Prepared W × ℕ × Colors.Store =>
      (v.2.1,v.2.2,v.1)) := by certify_cost
  exact Checked.pipe (.input Move.swap (.frame enlist_checked))
    (.input mv (.frame (Posts.start_checked f r e)))

def register (e : Scalar Bit R) (declare : Declare W R Y) :
    Code (Office W) (Prepared W × Posts.State f) :=
  declare.pipe ⟨inject f r,inject_checked f r e⟩

variable {f r} {e : Scalar Bit R} {π : Posts.Plan f d} {x : Posts.Date π}
  {u : Front (Fin d)} {p : Prepared W} {a₀ : Posts.ArrayOf R} {y : Y}

theorem inject_spec (fit : Seed.Fits (ledger p) u)
    (sub : x.base.Refines u) (fresh : π.p.date x.index = 0)
    (base : x.labels a₀) (active : x.config y) :
    let q := inject f π.r (p,(π.b,a₀),y)
    q.1.1 = p ∧ Posts.Good x u q.1.2 ∧
      q.2 + Posts.credit x u q.1.2 ≤ π.opening + x.reserve + 10+33*d := by
  obtain ⟨l,rep,seed,fee⟩ := enlist_spec fit
  obtain ⟨good,price⟩ := Posts.start_spec active fresh base rep sub
  simp only [inject,Cost.bind,frame,seed,true_and]
  exact ⟨good,by omega⟩

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Queries GMP.Shell.Meta

variable {W R Y : Type} {f : Posts.System R Y} {r : R} {e : Scalar Bit R}
  {π : Posts.Plan f d} {x : Posts.Date π} {u : Front (Fin d)}
  {p : Prepared W} {z : Office W} {a₀ : Posts.ArrayOf R} {y : Y}
  {declare : Declare W R Y}

theorem register_spec (fit : Seed.Fits (ledger p) u) (default_eq : π.r = r)
    (declared : (declare.run z).1 = (p,(π.b,a₀),y))
    (sub : x.base.Refines u) (fresh : π.p.date x.index = 0)
    (base : x.labels a₀) (active : x.config y) :
    let q := (register f r e declare).run z
    q.1.1 = p ∧ Posts.Good x u q.1.2 ∧
      q.2 + Posts.credit x u q.1.2 ≤
        (declare.run z).2 + π.opening + x.reserve + 11+33*d := by
  obtain ⟨same,good,fee⟩ := inject_spec fit sub fresh base active
  simp only [register,Routine.pipe,Cost.bind,declared,←default_eq]
  exact ⟨same,good,by omega⟩

variable {w : W} {v : Tour.History.Data} {L : Trail.Library} {U : FixedStore}
  {h : FrozenChart G s t k a} {ε : Bool}

theorem seed_fit (h : FrozenChart G s t k a) (L : Trail.Library) (w : W)
    (v : Tour.History.Data) (U : FixedStore) (ε : Bool) :
    Seed.Fits (ledger (static h L w v U)) (h.atStart ε) := by
  rw [FrozenChart.atStart,h.empty_front]
  exact h.seed_fits

def startup (prep : ReadWords W) (build : Translate) (f : Posts.System R Y)
    (r : R) (e : Scalar Bit R) (declare : Declare W R Y) :
    Code Base (Prepared W × Posts.State f) :=
  (install prep build).pipe (register f r e declare)

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Queries GMP.Shell.Meta

variable {W R Y : Type} {f : Posts.System R Y} {r : R} {e : Scalar Bit R}
  {π : Posts.Plan f (numRows n m)} {x : Posts.Date π}
  {a₀ : Posts.ArrayOf R} {y : Y} {declare : Declare W R Y}
  {w : W} {v : Tour.History.Data} {L : Trail.Library} {U : FixedStore}
  {h : FrozenChart G s t k a} {ε : Bool} {cmd : Kernel.Params}
  {prep : ReadWords W} {build : Translate} {z : Base}

def initialRate (c d : ℕ) := setupRate c d + 1530

theorem startup_at (sh : Budget.Shape n m k)
    (first : ((install prep build).run z).1 = (static h L w v U,resident h cmd ε v))
    (paid : ((install prep build).run z).2 ≤ setupRate c d*(m*Time.width n))
    (default_eq : π.r = r)
    (declared : (declare.run (static h L w v U,resident h cmd ε v)).1 =
      (static h L w v U,(π.b,a₀),y))
    (sub : x.base.Refines (h.atStart ε)) (fresh : π.p.date x.index = 0)
    (base : x.labels a₀) (active : x.config y) :
    let q := (startup prep build f r e declare).run z
    q.1.1 = static h L w v U ∧ Posts.Good x (h.atStart ε) q.1.2 ∧
      q.2 + Posts.credit x (h.atStart ε) q.1.2 ≤ initialRate c d*(m*Time.width n)
        + (declare.run (static h L w v U,resident h cmd ε v)).2 + π.opening + x.reserve := by
  obtain ⟨same,ok,fee⟩ := register_spec (e := e) (seed_fit h L w v U ε)
    default_eq declared sub fresh base active
  simp only [startup,Routine.pipe_val,Routine.pipe_cost,first]
  refine ⟨same,ok,?_⟩
  have bound := sh.bound
  have major := sh.charged
  have positive := sh.pairs
  rw [initialRate,add_mul]
  omega

end GMP.Panels.Shelf
