import GMP.Time.Search.DepotAdmit

/-!
# An empty active directory, including the row for the sentinel
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

theorem pocket_cell : GMP.Cost.Cell Bit Pocket :=
  .pair (.pair Canopy.store_cell VEB.index_cell) (.ref Locker.cell)

def initial (s : Store) (K : ℕ) (u : Film) (h : ℕ) (m : Canopy.Store) (b : VEB.Index) : Rack :=
  ⟨Session.first s K u h,m,b,fun _ => (1,1),#[vacant,vacant],[]⟩

abbrev Initialize := Session.Start × Bank × Logs

abbrev ActiveBase := (Session.Pad × Bank) × Logs

def tables (z : ActiveBase) : Run (ActiveBase × Rows) := Cost.frame Cost.newArray (z,())

def addVacant (u : Rows) : Run Rows :=
  Cost.bind (Cost.extend u 0 Locker.empty) fun v =>
  Cost.bind (Cost.extend v 0 0) fun t => Cost.appendCell (t.1.1,t.1.2,t.2)

def build (z : Initialize) : Run Active :=
  Cost.bind (Cost.frame Session.openBook ((z.2.1,z.2.2.1),z.1,z.2.2.2)) fun a =>
  Cost.bind (tables ((a.2.1,a.1.1),a.1.2,a.2.2)) fun b =>
  Cost.bind (Cost.frame addVacant b) fun c =>
  Cost.bind (Cost.frame addVacant c) fun d => ret ((d.1.1.1,d.1.1.2,d.2),d.1.2)

theorem tables_checked : Checked Bit tables :=
  .input (p:=fun t : ActiveBase => (t,())) (q:=Cost.frame Cost.newArray)
    (.save .unit (.lit .unit ())) (.frame (.newArray Locker.cell))

theorem addVacant_checked : Checked Bit addVacant := by certify_cost [saveData]
theorem build_checked : Checked Bit build := by
  certify_cost [Session.openBook_checked,tables_checked,addVacant_checked]

theorem addVacant_spec (u : Rows) : addVacant u = (u.push vacant,8) := rfl

variable {s : Store} {f' : Film} {h : ℕ}

theorem initial_credit (g : Rates) (s : Store) (K : ℕ) (u : Film)
    (h : ℕ) (m : Canopy.Store) (b : VEB.Index) :
    credit g (initial s K u h m b) = 0 := by
  simp [credit,tax,initial,vacant,excess]

theorem initial_ready
    (q : Session.Bound (Session.first s g.clusters f' h)
      g.size g.clusters g.height (fun _ => (1,1)) m idx)
    (l : Piece.Loaded (Session.first s g.clusters f' h) g.clusters g.slots v r)
    (a : 16 ≤ g.threshold) (b : g.threshold+4 ≤ g.slots) :
    Ready g (initial s g.clusters f' h m idx) v r := by
  refine ⟨⟨q,l,a,b,(fun _ t => nomatch t),rfl⟩,?_,fun _ _ => Nat.zero_le _⟩
  intro i u
  rw [Session.only u.1]
  rfl

def setup (g : Rates) (a : Site) :=
  256+16*a.height+378*VEB.layers g.size+Print.fee a.base a.height

theorem build_spec (q : GMP.Near.Physical s g.size g.clusters g.height)
    (p : Incidence s g.size) (t : 0 < g.clusters) (u : f'.2 ≤ g.clusters)
    (k : 0 < f'.1.1) (e : 0 < h) (d : Parcel.roof g.height < 2^h)
    (l : Piece.Loaded (Session.first s g.clusters f' h) g.clusters g.slots v r)
    (a : 16 ≤ g.threshold) (b : g.threshold+4 ≤ g.slots) (x : Tickets) (y : Batch) :
    ∃ m idx z c, build (((s,f'),h,g.clusters,VEB.layers g.size),(v,r),x,y) =
      ((initial s g.clusters f' h m idx).state v r x z,c) ∧
      Ready g (initial s g.clusters f' h m idx) v r ∧
      Added y z (Session.first s g.clusters f' h).fixed ∧
      c+z.size ≤ y.size+setup g (Session.first s g.clusters f' h) := by
  obtain ⟨m',b',z,c,w,j,o,n⟩ := Session.openBook_spec q p t u k e d y
  refine ⟨m',b',z,c+(3+(8+(8+0+1)+1)+1)+1,?_,initial_ready j l a b,o,?_⟩
  · simp only [build,Cost.bind,Cost.frame,w,tables,Cost.newArray,addVacant_spec,ret]
    rfl
  simp only [setup,Session.first,Site.base]
  omega

end GMP.Search.Depot

