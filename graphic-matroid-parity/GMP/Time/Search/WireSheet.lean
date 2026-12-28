import GMP.Time.Search.WirePress

/-!
# Complete enumeration by mixed-radix scalar addresses
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
variable {E T : Type} {n b c : ℕ} {R : Relation}

structure Sheet (E T : Type) where
  ix : Codec T
  issue : E × ℕ × T → Run Lane
  expr : Expr Bit issue

namespace Sheet

variable (s : Sheet E T)

abbrev Job (E : Type) := ((E × ℕ) × ℕ) × Batch

def generator (x : (E × ℕ) × ℕ) :=
  Cost.bind (s.ix.coordinates (x.1.2,x.2)) fun u => s.issue (x.1.1,u)

theorem generator_expr : Expr Bit s.generator := by
  unfold generator
  certify_cost [s.ix.coordinates_expr,s.expr]

def press : Press (E × ℕ) := ⟨s.generator,s.generator_expr⟩

def write (x : Job E) :=
  Cost.bind (s.ix.bound (x.1.1.2,x.1.2)) fun n =>
  Cost.bind (s.press.sweep ((x.1.1,n),x.2)) fun y =>
  ret (y.1.1,y.2)

theorem write_checked : Checked Bit s.write := by
  unfold write
  certify_cost [s.ix.bound_expr,s.press.sweep_checked]

def volume (b n : ℕ) := (s.ix.bound (b,n)).1

theorem volume_eq (b n : ℕ) : s.volume b n = n * (s.ix.size b).1 := rfl

structure Correct (e : E) (b n c : ℕ) (R : Relation) : Prop where
  positive : 0 < b
  price : ∀ i < n, ∀ t, s.ix.valid b t → (s.issue (e,i,t)).2 ≤ c
  legal : ∀ i < n, ∀ t, s.ix.valid b t → (s.issue (e,i,t)).1 ≠ skip →
    ∃ u v, (s.issue (e,i,t)).1 = arrow u v ∧ R u v
  all : ∀ ⦃u v⦄, R u v → ∃ i < n, ∃ t, s.ix.valid b t ∧ (s.issue (e,i,t)).1 = arrow u v

variable {s} {e : E}

theorem Correct.time (q : s.Correct e b n c R) (i : ℕ) (h : i < s.volume b n) :
    (s.press.emit ((e,b),i)).2 ≤ 2*s.ix.work+7+c+1 := by
  obtain ⟨u,v⟩ := s.ix.coordinates_spec q.positive h
  exact Nat.add_le_add_right
    (Nat.add_le_add (s.ix.coordinates_le b i) (q.price _ u _ v)) _

theorem Correct.bundle (q : s.Correct e b n c R) :
    Bundle (s.press.lists (e,b) (s.volume b n)) R := by
  constructor
  · intro x m z
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,v⟩ := s.ix.coordinates_spec q.positive (List.mem_range.mp h)
    exact q.legal _ u _ v z
  intro u v y
  obtain ⟨i,h,t,x,r⟩ := q.all y
  obtain ⟨k,d⟩ := s.ix.address_spec q.positive h x
  refine List.mem_map.mpr ⟨_,List.mem_range.mpr k,?_⟩
  simp only [press,generator,Cost.bind,d,r]

def budget (b n c : ℕ) :=
  s.ix.work+6+s.volume b n*(2*s.ix.work+15+c)

theorem Correct.write (q : s.Correct e b n c R) (x : Batch) :
    ∃ y d, s.write (((e,b),n),x) = ((e,y),d) ∧ Added x y R ∧
      d ≤ s.budget b n c := by
  obtain ⟨y,d,r,h,t⟩ := s.press.spec (e,b) x _ q.time q.bundle
  have f := s.ix.bound_le b n
  refine ⟨y,(s.ix.bound (b,n)).2+(d+0+1)+1,?_,h,?_⟩
  · simp only [Sheet.write,Cost.bind,← show s.volume b n = (s.ix.bound (b,n)).1 from rfl,r,ret]
  unfold budget
  rw [show 2*s.ix.work+7+c+1+7=2*s.ix.work+15+c by omega] at t
  omega

end Sheet

end GMP.Search.Wire.Print

