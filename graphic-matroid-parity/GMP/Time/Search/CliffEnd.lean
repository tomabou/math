import GMP.Time.Search.CliffRound

/-!
# Four rounds suffice even on an unbalanced history
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

namespace Oracle

variable {E : Type} {a : Oracle E} {p : Strip} {e : E} {i h : ℕ}

theorem Valid.upto (g : a.Valid p e) (n : ℕ) :
    ∃ j r d, Cost.loop n (fun _ => a.round) (box p e 0 #[]) = (box p e j r,d) ∧
      p.Trail 0 r.toList j ∧ r.size ≤ n*(p.columns+1) ∧
      (j < p.length → n+1 ≤ (p.score j).1) ∧ d ≤ 1+n*(a.fee p+2) := by
  induction n with
  | zero =>
    exact ⟨0,#[],1,rfl,.nil _,by simp,fun h => (p.active _ h).1,by simp⟩
  | succ n ih =>
    obtain ⟨i,b,c,q,t,u,h,v⟩ := ih
    obtain ⟨j,r,l,d,s,w,x,y,z,f,fee⟩ := g.round i b
    refine ⟨j,r,c+d+2,?_,?_,?_,?_,?_⟩
    · rw [Cost.loop_succ]
      simp only [q,s]
    · rw [x]
      exact t.concat w
    · rw [← Array.length_toList,x,List.length_append,Array.length_toList,Nat.succ_mul]
      exact Nat.add_le_add u y
    · intro m
      exact (h (z.trans m)).trans_lt (f m)
    rw [Nat.succ_mul]
    omega

theorem Valid.run (g : a.Valid p e) :
    ∃ r d, a.run ((e,p.columns,p.owner),p.node 0) = ((e,r),d) ∧
      (∃ i ≥ p.length, p.Trail 0 r.toList i) ∧ r.size ≤ 4*(p.columns+1) ∧
      d ≤ 4+4*(a.fee p+2) := by
  obtain ⟨j,r,d,t,q,u,h,c⟩ := g.upto 4
  have z : p.length ≤ j := le_of_not_gt fun m => by
    have := h m
    have := (p.active j m).2
    omega
  refine ⟨r,1+(d+0+1)+1,?_,⟨_,z,q⟩,u,by omega⟩
  unfold box at t
  simp only [Oracle.run,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,
    traverse,t,ret]

end Oracle

end GMP.Search.Cliff

