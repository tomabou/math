import GMP.Cluster.Rake.Readback
import GMP.Cluster.Rake.Complete

/-!
# Simulation of the descending passes

The invariant retains the actual input state of the charged program.
All allocations, index arithmetic, guard tests and slot edits in each
round are accounted for by the same evaluation.
-/

namespace GMP.Cluster.Rake

open GMP.Cost GMP.Reduction.ArrayCode

def Pending (N b r k : ℕ) (f : Shape) (s : State) :=
  ∃ a p, Balanced N s.1.1 b r f a p ∧ Stored N s.1.1 a p s ∧ Round b k a

def StageAt (N : ℕ) (f : Shape) (r : ℕ) (s : State) :=
  Credit N r s.1.1 ∧ ∃ a p, Balanced N s.1.1 s.1.1 r f a p ∧ Stored N s.1.1 a p s

variable {N n b r k i : ℕ} {f : Shape} {s : State}

theorem Pending.decrease (h : Pending N b r (k+1) f s) (eq : N-i = k+1) :
    Pending N b r k f (step N b i s).1 ∧ (step N b i s).2 ≤ 57 := by
  obtain ⟨a,p,bal,st,rd⟩ := h
  have tree := bal.indexed.toArbor
  let x := k+1
  obtain ⟨key,cost⟩ := st.target x b
  have plan := choose (x := x) tree (rd.pending x le_rfl)
  simp only [step,Cost.bind,Cost.sub,eq,show k+1 = x from rfl,key,branch,Cost.eq,ret]
  rcases plan with ⟨zero,none⟩|⟨nz,ok⟩
  · simp only [zero,decide_true,ite_true]
    exact ⟨⟨a,p,bal,st,rd.skip none⟩,by omega⟩
  have lx := ok.legal.child.1
  obtain ⟨lt,ly⟩ := tree.below _ _ ok.legal.child
  have small : s.1.1+1 < 2*N := by
    have total := bal.count
    have remove := tree.count_merge ok.legal Nat.one_pos
    have left := (tree.merged ok.legal Nat.one_pos).positive
    omega
  have post := st.contract_preserves small (tree.bound _ lx) (tree.bound _ ly) lt.ne
    (bal.valid lx) (bal.valid ly)
  have paid := (st.run (bal.valid lx) (bal.valid ly)).2
  have after := rd.move tree ok.legal (show b < s.1.1+1 by have := bal.bound; omega)
  simp only [nz,decide_false,Bool.false_eq_true,ite_false]
  refine ⟨?_,by omega⟩
  unfold Pending
  rw [post.current]
  exact ⟨_,_,bal.grow ok,post,after⟩

theorem StageAt.pass (h : StageAt N f r s) :
    StageAt N f (r+1) (pass N s).1 ∧ (pass N s).2 ≤ 1+59*N := by
  let P := fun i z => Pending N s.1.1 r (N-i) f z
  obtain ⟨cr,a,p,bal,st⟩ := h
  have start : P 0 s := ⟨a,p,bal,st,bal.indexed.starts⟩
  have one (i : ℕ) (hi : i < N) (z : State) (hz : P i z) :
      P (i+1) (step N s.1.1 i z).1 ∧ (step N s.1.1 i z).2 ≤ 57 := by
    have eq : N-i = (N-(i+1))+1 := by omega
    dsimp only [P] at hz
    rw [eq] at hz
    exact hz.decrease eq
  obtain ⟨done,price⟩ := loop_bound P start one
  simp only [P,Nat.sub_self] at done
  obtain ⟨a',p',inv,stored,all⟩ := done
  obtain ⟨next,credit⟩ := inv.advance all cr
  exact ⟨⟨credit,a',p',next,stored⟩,by unfold Rake.pass; omega⟩

theorem StageAt.run (h : StageAt N f 0 s) (t : ℕ) :
    StageAt N f t (run N t s).1 ∧ (run N t s).2 ≤ 1+t*(3+59*N) := by
  have result := loop_bound (body := fun _ => Rake.pass N) (n := t) (StageAt N f) h
    (fun _ _ _ ok => ok.pass)
  rw [show 1+59*N+2 = 3+59*N by omega] at result
  exact result

theorem StageAt.done (h : StageAt (2*n+1) f (rounds n) s) :
    ∃ p, Complete (2*n+1) (rounds n) f p ∧ ∀ i, Valid (4*n+1) i → draft s i = (p i).code := by
  obtain ⟨credit,a,p,bal,stored⟩ := h
  have total := bal.count
  have pos := bal.indexed.positive
  have over := credit.closed
  unfold remaining at over
  have eq : 4*n+1 = s.1.1 := by omega
  exact ⟨p,bal.complete credit,by rw [eq]; exact stored.read⟩

end GMP.Cluster.Rake
