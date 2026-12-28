import GMP.Time.Search.SessionFork

/-!
# Emission of consecutive blocks of gate tables
-/

namespace GMP.Search.Wire.Session

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Parcel
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {o : Directory} {c f : ℕ}

abbrev Book := Pad × ℕ × Batch
abbrev Emit := Pad × Batch

def write (z : ℕ × Book) : Run Book :=
  let u := z.2.1
  Cost.bind (Cost.add z.2.2.1 z.1) fun i =>
  Cost.bind (Cost.frame Print.put ((u.2.2,z.2.2.1),(((u.1.1,u.2.1),u.1.2),i),z.2.2.2)) fun p =>
  let w := p.2.1.1
  ret (((w.1.1,w.2),w.1.2,p.1.1),p.1.2,p.2.2)

def writeMany (n : ℕ) (z : Book) : Run Emit :=
  Cost.bind (Cost.loop n (fun i r => write (i,r)) z) fun t => ret (t.1,t.2.2)

theorem write_checked : Checked Bit write := by certify_cost [Print.put_checked]
theorem writeMany_checked (n : ℕ) : Checked Bit (writeMany n) := by certify_cost [write_checked]

variable {n : ℕ}
def arc (a : Site) (i n : ℕ) : Relation := fun u v => ∃ j < n, a.Static (i+j) u v

theorem Bound.write (g : Bound a N K H o m b) (h : a.tree.node (i+j)) (x : Batch) :
    ∃ y c, Session.write (j,pad a m b,i,x) = ((pad a m b,i,y),c) ∧
      Added x y (a.Static (i+j)) ∧ c+y.size ≤ x.size + (Print.fee a.base a.height+3) := by
  obtain ⟨y,d,t,w,r⟩ := Print.put_spec (g.given h) x
  refine ⟨y,1+(d+0+1)+1,?_,w,by omega⟩
  unfold Print.request at t
  simp only [Session.write,pad,Cost.add,Cost.bind,Cost.frame,t,ret]

theorem Bound.series (g : Bound a N K H o m b) (h : ∀ j < n, a.tree.node (i+j)) (x : Batch) :
    ∃ y c, Cost.loop n (fun j r => Session.write (j,r)) (pad a m b,i,x) = ((pad a m b,i,y),c) ∧
      Added x y (arc a i n) ∧ c+y.size ≤ x.size + 1 + n*(Print.fee a.base a.height+5) := by
  induction n with
  | zero =>
    refine ⟨x,1,rfl,⟨[],by simp,?_,?_⟩,by omega⟩
    · simp
    intro _ _ q
    simp [arc] at q
  | succ n ih =>
    obtain ⟨u,d,t,v,r⟩ := ih (fun j h' => h j (Nat.lt_succ_of_lt h'))
    obtain ⟨y,c,e,a',l⟩ := g.write (h n (Nat.lt_succ_self _)) u
    refine ⟨y,d+c+2,?_,v.join a' ?_,?_⟩
    · rw [Cost.loop_succ,t]
      simp only [e]
    · intro u v
      simp only [arc,Nat.lt_succ_iff_lt_or_eq,or_and_right,exists_or,exists_eq_left]
    rw [Nat.succ_mul]
    omega

theorem Bound.writeMany (g : Bound a N K H o m b) (h : ∀ j < n, a.tree.node (i+j)) (x : Batch) :
    ∃ y c, Session.writeMany n (pad a m b,i,x) = ((pad a m b,y),c) ∧
      Added x y (arc a i n) ∧ c+y.size ≤ x.size + 2 + n*(Print.fee a.base a.height+5) := by
  obtain ⟨y,c,e,v,l⟩ := g.series h x
  refine ⟨y,c+0+1,?_,v,by omega⟩
  simp only [Session.writeMany,Cost.bind,e,ret]

end GMP.Search.Wire.Session

