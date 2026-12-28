import GMP.Time.Search.AtlasTrack

/-!
# The physical table for four-mark traversals
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

abbrev Env := (Canopy.Store × Store) × Four

def hop (z : Env × ℕ × ℕ) := Canopy.jump (z.1.1.1.2,z.2)

def read (z : Env × ℕ) : Run Cliff.Score :=
  branch (Cost.eq z.2 0) (fun _ => ret (5,4)) fun _ =>
  Cost.bind (Canopy.row (z.1.1.1,z.2)) fun r =>
  Cost.bind (observe ((z.1.1.2,r.1),z.1.2)) summarize

theorem hop_expr : Expr Bit hop := by certify_cost [Canopy.jump_expr]
theorem read_expr : Expr Bit read := by
  certify_cost [Canopy.row_expr,observe_expr,summarize_expr]

def oracle : Cliff.Oracle Env := ⟨hop,read,hop_expr,read_expr,102⟩

variable {a : Four} {t h : ℕ} {b : Canopy.Store}

theorem read_spec (r : Canopy.Records p h b) (n : p.node i) (s : Store) (a : Four) :
    ∃ d, read (((b,s),a),i) = (score s p a i,d) ∧ d ≤ 102 := by
  obtain ⟨v,q,z⟩ := observe_spec s (p.shape i) a
  obtain ⟨u,f,c⟩ := summarize_spec (flags s p a i)
  refine ⟨1+(1+(v+u+1)+1)+1,?_,by omega⟩
  unfold flags Canopy.Tree.shape at f
  unfold Canopy.Tree.shape at q
  simp only [read,branch,Cost.eq,decide_eq_true_eq,ite_eq_right n.1.ne',
    Cost.bind,r.row n.2,q,f,score_eq _ _ n,flags,Canopy.Tree.shape]

theorem Track.valid (w : Track s K H p a t i h) (r : Canopy.Records p h b) :
    oracle.Valid w.strip ((b,s),a) := by
  constructor
  · intro j k g
    refine ⟨5,?_,by decide⟩
    have e := r.powers.jump (w.tile.proper.closed.up w.leaf.1.2 j) g
    rw [Canopy.Tree.path,← Canopy.Tree.up_add] at e
    exact e
  intro j d
  exact read_spec r (w.tile.proper.ancestor w.leaf.1.2 d) s a

def invoke (z : Env × ℕ × ℕ) : Run (Env × Cliff.Log) :=
  oracle.run ((z.1,z.1.1.1.2.1,z.2.1),z.2.2)

theorem invoke_checked : Checked Bit invoke := by certify_cost [oracle.run_checked]

theorem Track.invoke (w : Track s K H p a t i h) (r : Canopy.Records p h b) :
    ∃ l d, Atlas.invoke (((b,s),a),t,i) = ((((b,s),a),l),d) ∧
      (∃ j ≥ p.depth i, w.strip.Trail 0 l.toList j) ∧
      l.size ≤ 4*(h+1) ∧ d ≤ 876+1300*h := by
  obtain ⟨l,d,x,u,v,c⟩ := (w.valid r).run
  refine ⟨l,d,?_,u,v,?_⟩
  · simp only [Atlas.invoke,r.powers.height]
    exact x
  change d ≤ 4+4*(h*(3*102+19)+2*102+12+2) at c
  omega

end GMP.Search.Atlas

