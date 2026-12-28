import GMP.Time.Search.CanopyPush

/-!
# Initializing a site with a sentinel and a single live root
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

def nullTree : Tree := ⟨1,fun _ => empty⟩

def source (K born gate : ℕ) : Row := ((K,0),(1,0),(born,gate),0)
def root (K born gate : ℕ) := nullTree.push (source K born gate)

def zero (h : ℕ) : Run Store :=
  Cost.bind (Cost.extend h 1 empty) fun v =>
  Cost.bind (Cost.extend v v.1 0) fun w =>
  ret (w.1.2,w.1.1,w.2)

def new (z : ℕ × ℕ × ℕ × ℕ) : Run Store :=
  Cost.bind (Cost.frame zero (z.2,z.1)) fun w =>
  push (w.2,((w.1.1,0),(1,0),w.1.2,0))

theorem zero_checked : Checked Bit zero := by certify_cost
theorem new_checked : Checked Bit new := by certify_cost [zero_checked,push_checked]

theorem null_path (t : ℕ) : nullTree.path 0 t = 0 := by
  unfold Tree.path
  generalize 2^t = n
  cases n <;> rfl

theorem zero_spec (h : ℕ) : Records nullTree h (zero h).1 ∧ (zero h).2 = 7+3*h := by
  refine ⟨⟨fun _ _ => Nat.zero_lt_one,rfl,?_,⟨rfl,?_,?_⟩⟩,?_⟩
  · intro i u
    have eq : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u)
    subst i; rfl
  · exact (Array.size_replicate ..).trans (one_mul h).symm
  · intro i u t d
    have eq : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u)
    subst i
    change (Array.replicate h 0)[0*h+t]? = _
    simp only [zero_mul,zero_add,Array.getElem?_replicate,ite_eq_left d,null_path]
  simp only [zero,Cost.bind,Cost.extend,Cost.alloc,ret]
  omega

theorem new_spec (h K d a : ℕ) :
    ∃ s, new (h,K,d,a) = (s,16+16*h) ∧ Records (root K d a) h s := by
  obtain ⟨m,q⟩ := zero_spec h
  obtain ⟨s,e,r⟩ := m.push (r:=source K d a) Nat.zero_lt_one
  refine ⟨s,?_,r⟩
  unfold source at e
  simp only [new,Cost.bind,Cost.frame,e,q]
  congr 1
  omega

end GMP.Search.Canopy

