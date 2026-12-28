import GMP.Time.Search.CliffCollect

/-!
# Advancing through a branch and increasing the number of marks
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

namespace Oracle

variable {E : Type} {a : Oracle E} {p : Strip} {e : E} {i h : ℕ}

theorem Valid.advance (g : a.Valid p e) (b : Log) (stop : p.blocked i 0) :
    ∃ r l d, a.advance (box p e i b) = (box p e (i+1) r,d) ∧ p.Trail i l (i+1) ∧
      r.toList = b.toList ++ l ∧ l.length ≤ 1 ∧
      (i+1 < p.length → (p.score i).1 < (p.score (i+1)).1) ∧ d ≤ 2*a.rate+10 := by
  obtain ⟨j,r,w⟩ := g.jump i 0 p.columns_pos
  rw [pow_zero] at r
  by_cases v : i+1 < p.length
  · have n := p.valid.mpr v
    obtain ⟨t,f,u⟩ := g.read _ v
    obtain ⟨z,c,a',h,x⟩ := pass_spec p e i (i+1) (i+1) b (p.fork (i+1))
    refine ⟨z,_,j+(1+(t+c+1)+1)+1,?_,.branch v (stop.finish v),h,?_,stop.finish,by omega⟩
    · unfold box Strip.fork at a'
      simp only [Oracle.advance,box,Cost.bind,r,branch,Cost.eq,decide_eq_true_eq,
        ite_eq_right n,f,a']
    unfold Strip.only
    split <;> simp
  have q := le_of_not_gt v
  have f := (p.last _).mpr q
  refine ⟨b,[],j+(1+0+1)+1,?_,.finish q,by simp,by simp,stop.finish,by omega⟩
  simp only [Oracle.advance,box,Cost.bind,r,branch,Cost.eq,f,decide_true,ite_true,ret]

def fee (a : Oracle E) (p : Strip) := p.columns*(3*a.rate+19)+2*a.rate+12

theorem Valid.round (g : a.Valid p e) (i : ℕ) (b : Log) :
    ∃ j r l d, a.round (box p e i b) = (box p e j r,d) ∧ p.Trail i l j ∧
      r.toList = b.toList ++ l ∧ l.length ≤ p.columns+1 ∧ i < j ∧
      (j < p.length → (p.score i).1 < (p.score j).1) ∧ d ≤ a.fee p := by
  obtain ⟨k,u,m,d,h,x,y,z,le,w,q,c⟩ := g.scan i b
  obtain ⟨r,l,j,v,t,f,s,next,c'⟩ := g.advance u q
  refine ⟨k+1,r,m++l,d+j+1,?_,.concat x t,?_,?_,by omega,?_,?_⟩
  · simp only [Oracle.round,Cost.bind,h,v]
  · rw [f,y,List.append_assoc]
  · rw [List.length_append]
    exact Nat.add_le_add z s
  · exact fun a => w.trans_lt (next a)
  unfold fee
  omega

end Oracle

end GMP.Search.Cliff

