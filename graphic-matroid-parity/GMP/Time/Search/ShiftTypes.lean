import GMP.Time.Search.Exterior

/-!
# Upward maps for point types

A new child gate has a permanent edge to a single parent type.
This type is computed from the child signature and the two lists
of candidates. The procedure applies even to signatures which no
leaf will ever realize.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Reduction.ArrayCode

def restrictRay (s : Store) (q : Mask) (k : ℕ) (t : Names k) (z x : ℕ) :=
  Cost.bind (encode s q (fun e => rays s e x) k t) fun i => dot k z i

def climb (s : Store) (q : Mask) (k : ℕ) (t : Names k) (z a : ℕ) (u : Names a) :=
  index (restrictRay s q k t z) a u

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {s : E → Store} {q : E → Mask}

theorem exprRestrictRay (v : View F s) (h : Reads F q) (k : ℕ) :
    Reads F (fun z : E × Names k × ℕ => restrictRay (s z.1) (q z.1) k z.2.1 z.2.2) := by
  have read : Reads F (fun z : E × ℕ => fun e => rays (s z.1) e z.2) :=
    Expr.input (.pair (.pair (.comp (.fst (.fst .arg)) v) (.snd .arg)) (.snd (.fst .arg))) exprRays
  have b := exprEncode (s := fun z : E × ℕ => s z.1)
    (.comp (.fst .arg) v) (h.focus (.fst .arg)) read k
  unfold Reads
  change Expr F (fun z : (E × Names k × ℕ) × ℕ =>
    restrictRay (s z.1.1) (q z.1.1) k z.1.2.1 z.1.2.2 z.2)
  unfold restrictRay
  apply letExpr
  · exact .input (.pair (.pair (.fst (.fst .arg)) (.snd .arg)) (.fst (.snd (.fst .arg)))) b
  exact .input (.pair (.snd (.snd (.fst (.fst .arg)))) (.snd .arg)) (exprDot k)

theorem exprClimb (v : View F s) (h : Reads F q) (k a : ℕ) :
    Expr F (fun z : (E × Names k × ℕ) × Names a =>
      climb (s z.1.1) (q z.1.1) k z.1.2.1 z.1.2.2 a z.2) :=
  exprIndex (exprRestrictRay v h k) a

end Syntax

variable {s : Store} {R A : Region} {q r w : Mask}
    {N d e k a z x : ℕ} {t : Names k} {u : Names a}

theorem index_ext (h : ∀ x ∈ Tuple.names k t, value (r x) = value (w x)) :
    (index r k t).1 = (index w k t).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Tuple.names,Finset.forall_mem_insert] at h
    have first : (r t.1).1 = (w t.1).1 := by
      have eq := h.1
      unfold value at eq
      cases f : (r t.1).1 <;> cases b : (w t.1).1 <;> simp_all only [flag,
        Bool.false_eq_true,ite_false,ite_true,zero_ne_one,one_ne_zero]
    simp only [index,Cost.bind,first,ih h.2]

theorem climb_lt (s : Store) (q : Mask) (k : ℕ) (t : Names k)
    (z a : ℕ) (u : Names a) : (climb s q k t z a u).1 < 2^a := index_lt _ _ _

def climbWork (k a d : ℕ) := a*(6+(work (d+18+3) k+17*k+1))

theorem climb_price (g : Incidence s N) (test : ReadsRegion N d R q)
    (small : ∀ x ∈ Tuple.names k t, x ≤ N+1) (z a : ℕ) (u : Names a) :
    (climb s q k t z a u).2 ≤ climbWork k a d := by
  apply index_le
  intro x _
  have read : ReadsMask N 18 (fun e => ray s e x) (fun e => rays s e x) :=
    fun e _ => rays_spec _ _ _
  exact Nat.add_le_add (Nat.add_le_add (encode_price g test read small) (dot_le k z _)) le_rfl

theorem ray_selected (g : Incidence s N) (test : ReadsRegion N d R q)
    (a : Anchor s N R k t) (out : Exterior s N R x) (he : e ≤ N) (mem : R e) :
    value (restrictRay s q k t (signature s e k t).1 x) = ray s e x := by
  classical
  have read : ReadsMask N 18 (fun e => ray s e x) (fun e => rays s e x) :=
    fun e _ => rays_spec _ _ _
  exact (identifies g (test.crop read) (a.ray_support g out)
    (restrict_null R (W := fun e => ray s e x) (ray_null g x)) he).trans (ite_eq_left mem)

theorem climb_spec (g : Incidence s N) (test : ReadsRegion N d R q)
    (child : Anchor s N R k t) (parent : Anchor s N A a u)
    (sub : ∀ e, Valid N e → R e → A e) (he : e ≤ N) (mem : R e) :
    (climb s q k t (signature s e k t).1 a u).1 = (signature s e a u).1 := by
  apply index_ext
  intro x hx
  exact (ray_selected g test child ((parent.2.2 _ hx).sub sub) he mem).trans (rays_spec _ _ _).1.symm

end GMP.Search.Geometry
