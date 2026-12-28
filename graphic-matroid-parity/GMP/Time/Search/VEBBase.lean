import GMP.Time.Search.VEBChoice

/-!
# The two-key base and a stopped recursive walk
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

variable {a : Array ℕ} {s : Sparse} {p x : ℕ} {S : Set ℕ}

theorem bottom_max (a : Array ℕ) (b : s.value (p+1) ≤ x+1) :
    bottom ((a,s),0,p,x) = (((a,s),s.value (p+1)-1),58) := by
  simp [bottom,Cost.bind,Cost.add,Cost.sub,Cost.le,Sparse.probe_eq,branch,b,ret]

theorem bottom_min (a : Array ℕ) (b : ¬s.value (p+1) ≤ x+1) :
    bottom ((a,s),0,p,x) = (((a,s),s.value p-1),58) := by
  simp [bottom,Cost.bind,Cost.add,Cost.sub,Cost.le,Sparse.probe_eq,branch,b,ret]

theorem base (a : Array ℕ) (v : Tree s.value p 0 S) (e : Has S x) :
    ∃ y, predCore 0 ((a,s),0,p,x) = (((a,s),y),58) ∧ Best S x y := by
  by_cases h : s.value (p+1) ≤ x+1
  · exact ⟨_,bottom_max a h,v.head.bestMax e h⟩
  exact ⟨_,bottom_min a h,v.head.bestMin e (Nat.lt_of_not_le h)⟩

theorem finished (r : Register) (h : ℕ) :
    ∃ y, predCore h (r,0,0,0) = ((r,y),58+6*h) := by
  induction h with
  | zero =>
    by_cases e : r.2.value (0+1) ≤ 0+1
    · exact ⟨_,bottom_max r.1 e⟩
    exact ⟨_,bottom_min r.1 e⟩
  | succ h ih =>
    obtain ⟨y,t⟩ := ih
    have f : down (r,0,0,0) = (((0,0,0),r,0,0,0),2) := rfl
    refine ⟨0,?_⟩
    simp only [core_step,f,t,return_old,Prod.mk.injEq,true_and]
    omega

theorem bounded (v : Tree s.value p 0 S) (a : Array ℕ) (e : Has S x) :
    ∃ y d, predCore 0 ((a,s),0,p,x) = (((a,s),y),d) ∧ Best S x y ∧ d ≤ 58+137*0 := by
  obtain ⟨_,r,m⟩ := base a v e
  exact ⟨_,_,r,m,by decide⟩

end GMP.Search.VEB

