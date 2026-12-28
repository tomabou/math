import GMP.Time.Search.CliffPass

/-!
# The largest power-of-two test at the current node
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

namespace Oracle

variable {E : Type} {a : Oracle E} {p : Strip} {e : E} {i h : ℕ}

theorem Valid.through (g : a.Valid p e) (u : h < p.columns) (i : ℕ) (b : Log) :
    ∃ r d, a.through (h,box p e i b) = (box p e (p.next i h) r,d) ∧
      r.toList = b.toList ++ p.announced i h ∧ d ≤ 3*a.rate+13 := by
  obtain ⟨c,q,z⟩ := g.jump i h u
  by_cases v : i+2^h < p.length
  · have n := p.valid.mpr v
    obtain ⟨s,f,w⟩ := g.read i ((Nat.le_add_right i (2^h)).trans_lt v)
    obtain ⟨t,y,l⟩ := g.read (i+2^h) v
    by_cases m : (p.score i).1 = (p.score (i+2^h)).1
    · obtain ⟨r,d,rn,push,cost⟩ := pass_spec p e i (i+2^h) i b (p.band i h)
      refine ⟨r,c+(1+(s+(t+(1+d+1)+1)+1)+1)+1,?_,?_,by omega⟩
      · unfold box Strip.band at rn
        simp only [Oracle.through,Strip.next,ite_eq_left (And.intro v m),box,Cost.bind,
          q,branch,Cost.eq,decide_eq_true_eq,ite_eq_right n,f,y,ite_eq_left m,rn]
      simp only [Strip.announced,ite_eq_left (And.intro v m),push]
    refine ⟨b,c+(1+(s+(t+(1+0+1)+1)+1)+1)+1,?_,?_,by omega⟩
    · simp only [Oracle.through,Strip.next,box,Cost.bind,q,branch,Cost.eq,decide_eq_true_eq,
        ite_eq_right n,f,y,m,and_false,ite_false,ret]
    simp [Strip.announced,m]
  have n := (p.last _).mpr (le_of_not_gt v)
  refine ⟨b,c+(1+0+1)+1,?_,by simp [Strip.announced,v],by omega⟩
  simp only [Oracle.through,Strip.next,box,Cost.bind,q,branch,Cost.eq,decide_eq_true_eq,
    ite_eq_left n,v,false_and,ite_false,ret]

theorem Valid.step (g : a.Valid p e) (j : ℕ) (u : j < p.columns) (i : ℕ) (b : Log) :
    let h := p.columns-(j+1)
    ∃ r d, a.step (j,box p e i b) = (box p e (p.next i h) r,d) ∧
      r.toList = b.toList ++ p.announced i h ∧ d ≤ 3*a.rate+17 := by
  obtain ⟨r,d,q,w,c⟩ := g.through (h:=p.columns-(j+1)) (by omega) i b
  refine ⟨r,1+(1+d+1)+1,?_,w,by omega⟩
  simp only [Oracle.step,Cost.bind,Cost.add,Cost.sub]
  rw [show (box p e i b).1.1.2.1 = p.columns from rfl,q]

end Oracle

end GMP.Search.Cliff

