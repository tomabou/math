import GMP.Time.Search.DepotQueue

/-!
# One action per distinct owner among the four marked ranks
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

def Visited (f : Four) (t i : ℕ) := ∃ j < t, item f j = i

theorem visited_succ :
    Visited f (t+1) i ↔ Visited f t i ∨ item f t = i := by
  simp only [Visited,Nat.lt_succ_iff_lt_or_eq,or_and_right,exists_or,exists_eq_left]

theorem visited_test (w : t < 4) :
    Visited f t i ↔
      (0<t ∧ f.1=i) ∨ (1<t ∧ f.2.1=i) ∨ (2<t ∧ f.2.2.1=i) := by
  constructor
  · rintro ⟨j,h,rfl⟩
    have m : j < 3 := by omega
    interval_cases j <;> simp [item] <;> omega
  rintro (⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩)
  · exact ⟨0,v,rfl⟩
  · exact ⟨1,v,rfl⟩
  exact ⟨2,v,rfl⟩

def there (z : (ℕ × ℕ) × ℕ × ℕ) :=
  Cost.bind (Cost.lt z.1.1 z.2.1) fun l =>
  Cost.bind (Cost.eq z.1.2 z.2.2) fun e => Cost.conj l e

def guard (z : Four × ℕ × ℕ) :=
  Cost.bind (there ((0,z.1.1),z.2)) fun u =>
  Cost.bind (there ((1,z.1.2.1),z.2)) fun v =>
  Cost.bind (there ((2,z.1.2.2.1),z.2)) fun w =>
  Cost.bind (Cost.disj v w) fun d => Cost.disj u d

theorem there_expr : Expr Bit there := by certify_cost
theorem guard_expr : Expr Bit guard := by certify_cost [there_expr]

theorem guard_spec (f : Four) (w : t < 4) (i : ℕ) :
    ((guard (f,t,i)).1 = true ↔ Visited f t i) ∧ (guard (f,t,i)).2 = 21 := by
  simp only [guard,there,Cost.bind,Cost.disj,Cost.conj,Cost.lt,Cost.eq,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,visited_test w]
  exact ⟨trivial,trivial⟩

def OwnerList (z : Rack) (p : Piece) (f : Four) :=
  f = Fast.names z.map (p.tokens z.site.board)

theorem owner_list (h : Ready g z v r) (e : Piece.Valid z.site g.size p)
    (q : OwnerList z p f) (d : j < 4) :
    z.site.tree.leaf (item f j) ∧
      regionAt z.site.board z.site.tree (item f j) (item (p.tokens z.site.board) j) := by
  rw [q,Fast.names_eq]
  exact h.index.locate _ (e.tidy h.valid.graphic j d)

theorem owners_cover (h : Ready g z v r) (q : OwnerList z p f)
    (l : z.site.tree.leaf i) (e : seen z.site i p) : Visited f 4 i := by
  obtain ⟨j,d,t⟩ := e
  rw [q]
  exact ⟨j,d,(Fast.names_eq ..).trans (h.index.unique l t)⟩

end GMP.Search.Depot

