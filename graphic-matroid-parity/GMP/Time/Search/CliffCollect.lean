import GMP.Time.Search.CliffGreedy

/-!
# Collecting all constant-score zones in one round
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

namespace Oracle

variable {E : Type} {a : Oracle E} {p : Strip} {e : E} {i h : ℕ}

theorem Valid.collect (g : a.Valid p e) (u : h ≤ p.columns) (i : ℕ) (b : Log) :
    ∃ j r l d, Cost.loop h (fun k w => a.step (k,w)) (box p e i b) =
      (box p e j r,d) ∧ p.Trail i l j ∧ r.toList = b.toList ++ l ∧
      l.length ≤ h ∧ i ≤ j ∧ (p.score i).1 = (p.score j).1 ∧
      p.blocked j (p.columns-h) ∧ d ≤ 1+h*(3*a.rate+19) := by
  induction h with
  | zero =>
    exact ⟨i,b,[],1,rfl,.nil _,by simp,le_rfl,le_rfl,rfl,p.start _,by simp⟩
  | succ h ih =>
    obtain ⟨j,r,l,d,q,t,c,v,le,w,s,x⟩ := ih (by omega)
    obtain ⟨y,m,z,append,fee⟩ := g.step h u j r
    let k := p.columns-(h+1)
    have cap : k < p.columns := by unfold k; omega
    have gap : p.columns-h = k+1 := by unfold k; omega
    rw [gap] at s
    refine ⟨p.next j k,y,l++p.announced j k,d+m+2,?_,
      .concat t (p.step_trace _ _ cap),?_,?_,le.trans (p.step_mono ..),w.trans (p.step_score ..),
      s.step,?_⟩
    · rw [Cost.loop_succ]
      simp only [q,z,k]
    · rw [append,c,List.append_assoc]
    · rw [List.length_append]
      exact Nat.add_le_add v (p.step_size ..)
    rw [Nat.succ_mul]
    omega

theorem Valid.scan (g : a.Valid p e) (i : ℕ) (b : Log) :
    ∃ j r l d, a.scan (box p e i b) = (box p e j r,d) ∧ p.Trail i l j ∧
      r.toList = b.toList ++ l ∧ l.length ≤ p.columns ∧ i ≤ j ∧
      (p.score i).1 = (p.score j).1 ∧ p.blocked j 0 ∧ d ≤ 1+p.columns*(3*a.rate+19) := by
  simpa only [Oracle.scan,box,Nat.sub_self] using g.collect le_rfl i b

end Oracle

end GMP.Search.Cliff

