import GMP.Time.Search.SessionStatic

/-!
# Initial and incremental installation of permanent relay arcs
-/

namespace GMP.Search.Wire.Session

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Parcel
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {o : Directory} {c f : ℕ}

def openBook (z : Start × Batch) : Run Emit :=
  Cost.bind (Cost.frame start (z.2,z.1)) fun t => writeMany 1 (t.2,1,t.1)

def update (z : (Pad × ℕ × Canopy.Plan) × Batch) : Run Emit :=
  Cost.bind (Cost.size z.1.1.2.1.1) fun n =>
  Cost.bind (Cost.frame fork ((z.2,n),z.1)) fun t => writeMany 5 (t.2,t.1.2,t.1.1)

theorem openBook_checked : Checked Bit openBook := by
  certify_cost [start_checked,writeMany_checked 1]

theorem update_checked : Checked Bit update := by
  certify_cost [fork_checked,writeMany_checked 5]

variable {s : Store} {u : Film} {h : ℕ}

theorem openBook_spec (p : GMP.Near.Physical s N K H) (g : Incidence s N) (r : 0 < K)
    (j : u.2 ≤ K) (t : 0 < u.1.1) (v : 0 < h) (e : roof H < 2^h) (l : Batch) :
    ∃ m b y d, openBook (((s,u),h,K,VEB.layers N),l) = ((pad (first s K u h) m b,y),d) ∧
      Bound (first s K u h) N K H (fun _ => (1,1)) m b ∧ Added l y (first s K u h).fixed ∧
      d + y.size ≤ l.size + 233+16*h+378*VEB.layers N+Print.fee u.1.1 h := by
  obtain ⟨m,b,d,eq,r',c'⟩ := start_spec p g r j t v e
  have n : ∀ z < 1, (first s K u h).tree.node (1+z) := by
    intro z l
    rw [show z = 0 by omega]
    exact r'.valid.tiling.proper.at_root
  obtain ⟨y,c,f,v',q⟩ := r'.writeMany n l
  refine ⟨m,b,y,d+c+1,?_,r',v'.change ?_,?_⟩
  · simp only [openBook,Cost.frame,Cost.bind,eq,f]
  · intro u v
    constructor
    · rintro ⟨i,a,t⟩
      rw [only a] at t
      exact ⟨0,by decide,t⟩
    rintro ⟨z,i,t⟩
    exact ⟨_,n _ i,t⟩
  change _ ≤ l.size + 2 + 1*(Print.fee u.1.1 h+5) at q
  omega

def newRows (a b : Site) : Relation := fun u v => ∃ i, a.created b i ∧ b.Static i u v

variable {w' : Canopy.Plan} {M : Multiset ℕ}

theorem Bound.update (g : Bound a N K H o m b) (h : a.tree.leaf i)
    (v : Balanced a.board K H (a.tree.shape i) M w'.1) (u : a.Current w'.2.1) (l : Batch) :
    ∃ m' b' y d, Session.update ((pad a m b,i,w'),l) = ((pad (a.expand i w') m' b',y),d) ∧
      Bound (a.expand i w') N K H (filled o a.board a.tree.count w'.1) m' b' ∧
      Added l y (newRows a (a.expand i w')) ∧
      d+y.size ≤ l.size+2258+3690*VEB.layers N+65*a.height+5*Print.fee a.base a.height := by
  obtain ⟨m',b',d,ed,r',c'⟩ := g.fork h v u
  have co : (a.expand i w').tree.count = a.tree.count+5 := Canopy.Tree.split_count ..
  have n : ∀ z < 5, (a.expand i w').tree.node (a.tree.count+z) := by
    intro z h'
    exact ⟨Nat.add_pos_left ((h.1.1).trans h.1.2) _,co.symm ▸ Nat.add_lt_add_left h' _⟩
  obtain ⟨y,c,f,v',q⟩ := r'.writeMany n l
  refine ⟨m',b',y,1+(d+c+1)+1,?_,r',v'.change ?_,?_⟩
  · simp only [Session.update,Cost.size,Cost.frame,Cost.bind,pad,g.records.size] at ed ⊢
    rw [ed]
    exact congrArg (fun r : Run Emit => (r.1,1+(d+r.2+1)+1)) f
  · intro u v
    constructor
    · rintro ⟨j,⟨⟨p,t⟩,z⟩,q⟩
      have k : a.tree.count ≤ j := le_of_not_gt (fun h => z ⟨p,h⟩)
      exact ⟨j-a.tree.count,by omega,by rw [Nat.add_sub_of_le k]; exact q⟩
    rintro ⟨z,k,t⟩
    exact ⟨_,⟨n z k,fun h => (not_lt.mpr (Nat.le_add_right _ _)) h.2⟩,t⟩
  change _ ≤ l.size + 2 + 5*(Print.fee a.base a.height+5) at q
  omega

end GMP.Search.Wire.Session

