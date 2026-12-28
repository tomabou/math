import GMP.Cluster.Tuple

/-!
# Pairing a fixed number of endpoint slots

An empty slot is zero. One unmatched endpoint is carried while the
other nonempty slots are paired in order. Each output slot is either
a pair of actual names or the empty pair.
-/

namespace GMP.Cluster.Tuple

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit

def join (x y : ℕ) : Run (ℕ × ℕ × ℕ) :=
  branch (Cost.eq x 0) (fun _ => ret (y,0,0)) fun _ =>
  branch (Cost.eq y 0) (fun _ => ret (x,0,0)) fun _ =>
  ret (0,x,y)

def pair : (k : ℕ) → Names k → Run (ℕ × Pairs k)
  | 0, _ => ret (0,())
  | k+1, t =>
    Cost.bind (pair k t.2) fun tail =>
    Cost.bind (join t.1 tail.1) fun out =>
    ret (out.1,out.2,tail.2)

def joined (ok : ℕ → Prop) (p : ℕ × ℕ) :=
  p = (0,0) ∨ (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ok p.1 ∧ ok p.2)

theorem exprPair {F : Type} [Field F] [DecidableEq F] (k : ℕ) :
    Expr F (pair k) := by
  induction k with
  | zero => exact .value (.pair .index .unit) (.lit (.pair .index .unit) (0,()))
  | succ k ih =>
    change Expr F (fun t : Names (k+1) => pair (k+1) t)
    unfold pair
    apply letExpr
    · exact .input (.snd .arg) ih
    apply letExpr
    · certify_cost
    exact .value (.pair .index (scalar (.pair .index .index) (k+1)))
      (.pair (.fst (.snd .arg)) (.pair (.snd (.snd .arg)) (.snd (.snd (.fst .arg)))))

theorem join_spec (x y : ℕ) (ok : ℕ → Prop)
    (a : x = 0 ∨ ok x) (b : y = 0 ∨ ok y) :
    let z := join x y
    (z.1.1 = 0 ∨ ok z.1.1) ∧ joined ok z.1.2 ∧ z.2 ≤ 4 ∧
    ∀ f : ℕ → Bit, f 0 = 0 →
      f x + f y = f z.1.1 + (f z.1.2.1 + f z.1.2.2) := by
  rcases a with rfl|a
  · simp [join,branch,Cost.eq,ret,joined,b]
    intro f hf
    simp [hf]
  by_cases hx : x = 0
  · subst x
    simp [join,branch,Cost.eq,ret,joined,b]
    intro f hf
    simp [hf]
  by_cases hy : y = 0
  · subst y
    simp [join,branch,Cost.eq,ret,joined,hx,a]
  simp [join,branch,Cost.eq,ret,joined,hx,hy,a,b.resolve_left hy]

theorem pair_spec (k : ℕ) (t : Names k) (ok : ℕ → Prop)
    (h : ∀ x ∈ names k t, x = 0 ∨ ok x) :
    let z := pair k t
    (z.1.1 = 0 ∨ ok z.1.1) ∧
    (∀ p ∈ list k z.1.2, joined ok p) ∧ z.2 ≤ 6*k ∧
    ∀ f : ℕ → Bit, f 0 = 0 →
      sum f k t = f z.1.1 + sum (fun p => f p.1 + f p.2) k z.1.2 := by
  induction k with
  | zero => simp [pair,list,sum,ret]; exact fun _ h => h.symm
  | succ k ih =>
    rw [names,Finset.forall_mem_insert] at h
    obtain ⟨a,b,c,d⟩ := ih t.2 h.2
    obtain ⟨a',b',c',d'⟩ := join_spec t.1 _ ok h.1 a
    simp only [pair,Cost.bind,ret,list,List.forall_mem_cons,sum]
    refine ⟨a',⟨b',b⟩,by omega,?_⟩
    intro f hf
    rw [d f hf,← add_assoc,d' f hf,add_assoc]

end GMP.Cluster.Tuple
