import GMP.Time.Search.AtlasBoundary

/-!
# Appending a complete four-round traversal to an existing log
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Cliff

theorem continued {E : Type} {p : Strip} {e : E} {a : Oracle E}
    (g : a.Valid p e) (b : Log) (n : ℕ) :
    ∃ j r l d, Cost.loop n (fun _ => a.round) (Cliff.box p e 0 b) =
       (Cliff.box p e j r,d) ∧
      p.Trail 0 l j ∧ r.toList = b.toList ++ l ∧ l.length ≤ n*(p.columns+1) ∧
      (j < p.length → n+1 ≤ (p.score j).1) ∧ d ≤ 1+n*(a.fee p+2) := by
  induction n with
  | zero =>
    exact ⟨0,b,[],1,rfl,.nil _,by simp,by simp,fun h => (p.active _ h).1,by simp⟩
  | succ n ih =>
    obtain ⟨i,h,l,c,q,t,v,u,w,j⟩ := ih
    obtain ⟨k,r,m,d,v',s,x,y,z,f,fee⟩ := g.round i h
    refine ⟨k,r,l ++ m,c+d+2,?_,t.concat s,?_,?_,?_,?_⟩
    · rw [Cost.loop_succ]
      simp only [q,v']
    · rw [x,v,List.append_assoc]
    · rw [List.length_append,Nat.succ_mul]
      exact Nat.add_le_add u y
    · intro a
      exact (w (z.trans a)).trans_lt (f a)
    rw [Nat.succ_mul]
    omega

abbrev Pointed := (Env × ℕ × ℕ) × Log

def addMark (z : Pointed) : Run (Env × Log) :=
  Cost.bind (oracle.traverse (((z.1.1,z.1.1.1.1.2.1,z.1.2.1),z.1.2.2),z.2)) fun u =>
    ret (u.1.1.1,u.2)

theorem addMark_checked : Checked Bit addMark := by
  certify_cost [oracle.traverse_checked]

variable {a : Four} {t h : ℕ} {b : Canopy.Store}

theorem Track.extend (w : Track s K H p a t i h) (r : Canopy.Records p h b) (q : Log) :
    ∃ y l d, addMark ((((b,s),a),t,i),q) = ((((b,s),a),y),d) ∧
      y.toList = q.toList ++ l ∧ Report s p a h (· = t) l ∧
      l.length ≤ 4*(h+1) ∧ d ≤ 876+1300*h := by
  obtain ⟨j,y,l,d,v,u,c,m,z,cost⟩ := continued (w.valid r) q 4
  have stop : w.strip.length ≤ j := le_of_not_gt fun g => by
    have n := z g
    have r := (w.strip.active _ g).2
    omega
  refine ⟨y,l,d+0+1,?_,c,w.cover ⟨_,stop,u⟩,m,?_⟩
  · change oracle.traverse (((((b,s),a),h,t),i),q) =
      ((((((b,s),a),h,t),p.up i j),y),d) at v
    simp only [addMark,r.powers.height,Cost.bind,v,ret]
  change d ≤ 1+4*(h*(3*102+19)+2*102+12+2) at cost
  omega

end GMP.Search.Atlas

