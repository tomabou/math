import GMP.Time.Search.AtlasExtend
import GMP.Time.Search.Wing

/-!
# All four traversals with a common output buffer
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Cliff

abbrev Travel := Four × Env × Log

def step (z : ℕ × Travel) : Run Travel :=
  Cost.bind (Flight.selectRank ((false,0),z.2.1,z.1)) fun x =>
  Cost.frame addMark (z.2.1,(z.2.2.1,z.1,x),z.2.2.2)

def doFour (w : Travel) := Cost.loop 4 (fun i t => step (i,t)) w

def travel (z : Four × Env) : Run (Env × Log) :=
  Cost.bind (Cost.extend z 0 (false,0,0)) fun w =>
  Cost.bind (doFour (w.1.1,w.1.2,w.2)) fun q => ret q.2

theorem step_checked : Checked Bit step := by
  certify_cost [Flight.selectRank_expr,addMark_checked]

theorem doFour_checked : Checked Bit doFour := by certify_cost [step_checked]

theorem travel_checked : Checked Bit travel := by
  certify_cost [doFour_checked]

def Aligned (s : Store) (K H : ℕ) (p : Tree) (a v : Four) (h : ℕ) :=
  ∀ t < 4, Track s K H p a t (item v t) h

variable {a v : Four} {h t : ℕ} {b : Canopy.Store}

theorem step_spec (w : Aligned s K H p a v h) (r : Canopy.Records p h b)
    (u : t < 4) (q : Log) :
    ∃ y l d, step (t,v,((b,s),a),q) = ((v,((b,s),a),y),d) ∧
      y.toList = q.toList ++ l ∧ Report s p a h (· = t) l ∧
      l.length ≤ 4*(h+1) ∧ d ≤ 884+1300*h := by
  obtain ⟨y,l,d,x,g,t',c,z⟩ := (w t u).extend r q
  obtain ⟨f,m⟩ := Flight.selectRank_spec false 0 t v
  change _ = item v t at f
  refine ⟨y,l,(Flight.selectRank ((false,0),v,t)).2+d+1,?_,g,t',c,by omega⟩
  simp only [step,Cost.bind,f,Cost.frame,x]

theorem initialReport (s : Store) (p : Tree) (a : Four) (h : ℕ) :
    Report s p a h (· < 0) [] :=
  ⟨by simp,by simp,by simp⟩

theorem travel_loop (w : Aligned s K H p a v h) (r : Canopy.Records p h b)
    (u : t ≤ 4) :
    ∃ y d, Cost.loop t (fun i z => step (i,z)) (v,((b,s),a),#[]) =
        ((v,((b,s),a),y),d) ∧
      Report s p a h (· < t) y.toList ∧
      y.size ≤ t*(4*(h+1)) ∧ d ≤ 1+t*(886+1300*h) := by
  induction t with
  | zero => exact ⟨#[],1,rfl,initialReport ..,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨x,c,g,n,j,z⟩ := ih (Nat.le_of_succ_le u)
    obtain ⟨y,l,d,v,m,a,f,q⟩ := step_spec w r u x
    refine ⟨y,c+d+2,?_,?_,?_,?_⟩
    · rw [Cost.loop_succ]
      simp only [g,v]
    · rw [m]
      exact n.merge a (by intros; omega) (by intros; omega)
    · rw [← Array.length_toList,m,List.length_append,Array.length_toList,Nat.succ_mul]
      exact Nat.add_le_add j f
    rw [Nat.succ_mul]; omega

theorem travel_spec (w : Aligned s K H p a v h) (r : Canopy.Records p h b) :
    ∃ y d, travel (v,((b,s),a)) = ((((b,s),a),y),d) ∧
      Report s p a h (· < 4) y.toList ∧
      y.size ≤ 16*(h+1) ∧ d ≤ 3548+5200*h := by
  obtain ⟨y,d,u,a,f,q⟩ := travel_loop w r (le_refl 4)
  refine ⟨y,1+(d+0+1)+1,?_,a,by omega,by omega⟩
  simp only [travel,doFour,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,u,ret]

end GMP.Search.Atlas

