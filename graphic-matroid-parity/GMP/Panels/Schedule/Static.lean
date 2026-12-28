import GMP.Panels.Schedule.Ranks
import GMP.Panels.Schedule.Feed

/-!
# The static room, the rank history and the remaining numerical state

Generation transfers ownership of the prepared directory to the
static room. The remaining state still contains the entire graph
and frozen input and the initialized dynamic rank history.  The
generation algorithm and its invariant are explicit parameters.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

abbrev Counts := ℕ × ℕ
abbrev FixedDirectory := Trail.Library × Array Shell.Meta
abbrev IndexIn := ℕ × FixedDirectory
abbrev FixedStore := Array (Counts × Counts)
abbrev Translate := Code IndexIn (IndexIn × FixedStore)
abbrev Warm := (Commit.Spot × Counts) × (Commit.Spot × Counts) × Counts
abbrev Sample (W : Type) :=
  (Counts × (Array Tree.Row × Tour.Points) × FixedDirectory) × W
abbrev Prepared (W : Type) := FixedStore × Sample W × Warm
abbrev Installed := (GMP.Input × Kernel.Feed) × Tour.History.Data
abbrev Office (W : Type) := Prepared W × Installed
abbrev Before (W : Type) := Installed × Counts × (Array Tree.Row × Tour.Points) × W

variable {W : Type}

def blank : Warm := (((false,0),0,0),((false,0),0,0),0,0)

def splitKit (z : Kit W) : Before W × IndexIn :=
  let x := z.1.1.1
  let a := x.2.1.2.2
  ((((x.1,x.2.1),z.1.2),a.palette.1.1,z.2,z.1.1.2),a.round,x.2.2)

theorem split_move : Move Bit (splitKit (W := W)) := by
  unfold splitKit
  certify_cost

def merge (z : Before W × IndexIn × FixedStore) : Office W :=
  let f := z.1.2
  ((z.2.2,((f.1,f.2.1,z.2.1.2),f.2.2),blank),z.1.1)

theorem merge_move : Move Bit (merge (W := W)) := by
  unfold merge blank
  certify_cost

def plugs (build : Translate) (z : Kit W) : Run (Office W) :=
  let raw := frame build.run (splitKit z)
  (merge raw.1,raw.2)

theorem plugs_checked (build : Translate) :
    Checked Bit (plugs (W := W) build) :=
  Checked.output (.input split_move (.frame build.checked)) merge_move

def install (prep : ReadWords W) (build : Translate) : Code Base (Office W) :=
  (create prep).pipe ⟨plugs build,plugs_checked build⟩

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable {W : Type} {w : W} {prep : ReadWords W} {ask : Get W}
  {v : Tour.History.Data} {h : FrozenChart G s t k a}
  {build : Translate} {U : FixedStore} {L : Trail.Library}
  {P : IndexIn → FixedStore → Prop} {r : Kernel.Params} {ε : Bool}

def Generates (build : Translate) (P : IndexIn → FixedStore → Prop) (d : ℕ) :=
  ∀ x, let out := build.run x
       out.1.1 = x ∧ P x out.1.2 ∧ out.2 ≤ 5+x.2.2.size*(d*(1+x.2.1.2.1)+7)

def source (h : FrozenChart G s t k a) (L : Trail.Library) (w : W) (v : Tour.History.Data) :
    Sample W := (((n,m),(a.rows,v.1.1),L,h.pack.1.1),w)

def static (h : FrozenChart G s t k a) (L : Trail.Library) (w : W) (v : Tour.History.Data)
    (U : FixedStore) : Prepared W := (U,source h L w v,blank)

def resident (h : FrozenChart G s t k a) (r : Kernel.Params) (ε : Bool) (v : Tour.History.Data) :
    Installed := ((GMP.encode G,h.feed ε r),v)

attribute [local irreducible] FrozenChart.pack

theorem plugs_eq
    (ready : (build.run (k,L,h.pack.1.1)).1 = ((k,L,h.pack.1.1),U)) :
    plugs build (wrap (GMP.encode G,h.pre ε r L) w v) =
      ((static h L w v U,resident h r ε v),(build.run (k,L,h.pack.1.1)).2) := by
  simp only [plugs,splitKit,merge,wrap,static,source,resident,frame,
    FrozenChart.pre,FrozenChart.feed,h.dimensions,h.round,ready]

theorem installed_eq (x : Base)
    (first : ((create prep).run x).1 = wrap x w v) :
    (install prep build).run x =
      let z := plugs build (wrap x w v)
      (z.1,((create prep).run x).2+z.2+1) := by
  simp only [install,Routine.pipe,Cost.bind,first]

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable {W : Type} {w : W} {prep : ReadWords W} {ask : Get W}
  {v : Tour.History.Data} {h : FrozenChart G s t k a}
  {build : Translate} {U : FixedStore} {L : Trail.Library}
  {P : IndexIn → FixedStore → Prop} {r : Kernel.Params} {ε : Bool}

def setupRate (c d : ℕ) := 242*c+506*d+1900

theorem static_charge (sh : Budget.Shape n m k) :
    (242*c+1500)*(m*Time.width n)+(5+Shell.Meta.numRows n m*
      (d*(1+Time.width (Tree.capacity n m))+7))+1 ≤ setupRate c d*(m*Time.width n) := by
  have dep : 1+Time.width (Tree.capacity n m) ≤ 11*Time.width n := by
    have := sh.depth
    have := Time.width_pos sh.vertices
    omega
  have amount := Nat.mul_le_mul sh.bound
    (Nat.add_le_add_right (Nat.mul_le_mul_left d dep) 7)
  apply (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left amount 5) _) 1).trans
  have := sh.charged
  have := sh.pairs
  unfold setupRate
  ring_nf
  omega

attribute [local irreducible] FrozenChart.pack

theorem install_spec (read : WordLaw prep ask c) (gen : Generates build P d)
    (sh : Budget.Shape n m k) (named : Routes.Named a.paths t) (lib : Trail.Valid h L)
    (r : Kernel.Params) (ε : Bool) :
    let z := (install prep build).run (GMP.encode G,h.pre ε r L)
    ∃ w v U, Certified h ask c w v ∧ P (k,L,h.pack.1.1) U ∧
      z.1 = (static h L w v U,resident h r ε v) ∧
      z.2 ≤ setupRate c d*(m*Time.width n) := by
  obtain ⟨w,v,cert,first,paid⟩ :=
    create_spec read h sh named (GMP.encode G,h.pre ε r L) rfl rfl
  obtain ⟨next,store,cost⟩ := gen (k,L,h.pack.1.1)
  dsimp only at cost
  rw [lib.amount,h.row_count] at cost
  refine ⟨w,v,_,cert,store,?_⟩
  rw [installed_eq _ first,plugs_eq (Prod.ext next rfl)]
  exact ⟨rfl,(Nat.add_le_add_right (Nat.add_le_add paid cost) 1).trans (static_charge sh)⟩

end GMP.Panels.Shelf
