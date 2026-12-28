import GMP.Time.Search.Tiny

/-!
# Boundary signatures and masks

A point is a leaf rank. Its signature consists of the incidences
of that rank on the rays from the root to the candidates. An odd
vertex of a restricted path is selected once, even if present several
times. The Boolean dot product recovers the restricted path.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Reduction.ArrayCode

def rays (s : Store) (e x : ℕ) :=
  branch (Cost.eq x 0) (fun _ => ret false) fun _ => path s e x 1

def signature (s : Store) (e k : ℕ) (t : Names k) := index (rays s e) k t

def selector (s : Store) (w : Mask) (k : ℕ) (t : Names k) :=
  Cost.bind (select s w k t) (index active k)

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {s : E → Store} {w : E → Mask}

theorem exprRays : Reads F (fun z : Store × ℕ => rays z.1 z.2) := by
  change Expr F (fun z : (Store × ℕ) × ℕ => rays z.1.1 z.1.2 z.2)
  unfold rays
  certify_cost [exprPath (F := F)]

theorem exprSignature (k : ℕ) :
    Expr F (fun z : (Store × ℕ) × Names k => signature z.1.1 z.1.2 k z.2) :=
  exprIndex exprRays k

theorem exprSelector (v : View F s) (r : Reads F w) (k : ℕ) :
    Expr F (fun z : E × Names k => selector (s z.1) (w z.1) k z.2) := by
  unfold selector
  apply letExpr
  · exact exprSelect v r k
  exact .input (.snd .arg) (exprActiveIndex k)

end Syntax

theorem rays_spec (s : Store) (e x : ℕ) :
    value (rays s e x) = ray s e x ∧ (rays s e x).2 ≤ 18 := by
  have := (path_spec s e x 1).2
  by_cases h : x = 0
  · simp [rays,branch,Cost.eq,value,ray,h,ret,flag]
  simp only [rays,branch,Cost.eq,decide_eq_true_eq,h,ite_false,ray,value,crossing]
  exact ⟨trivial,by omega⟩

theorem signature_lt (s : Store) (e k : ℕ) (t : Names k) :
    (signature s e k t).1 < 2^k := index_lt _ _ _

theorem signature_le (s : Store) (e k : ℕ) (t : Names k) :
    (signature s e k t).2 ≤ k*24 :=
  index_le (c := 18) (fun x _ => (rays_spec _ _ x).2)

theorem selector_lt (s : Store) (w : Mask) (k : ℕ) (t : Names k) :
    (selector s w k t).1 < 2^k := index_lt _ _ _

theorem choose_filtered (s : Store) (w : Mask) (x : ℕ) (seen : Bool) :
    (choose s w x seen).1 = 0 ∨ (choose s w x seen).1 = x := by
  cases a : (sample s w x).1 <;> cases seen <;>
    by_cases h : x = 0 <;> simp [choose,branch,ret,Cost.eq,h,a]

theorem dot_select (s : Store) (e : ℕ) (w : Mask) (k : ℕ) (t : Names k) :
    value (dot k (signature s e k t).1 (selector s w k t).1) =
    Tuple.sum (ray s e) k (select s w k t).1 := by
  unfold signature selector
  induction k with
  | zero => simp [dot,value,ret,Tuple.sum,flag]
  | succ k ih =>
    simp only [index,select,Cost.bind,ret,Tuple.sum,dot_prepend]
    rw [show flag ((rays s e t.1).1 = true) = ray s e t.1 from (rays_spec s e t.1).1]
    apply congrArg₂ (· + ·) _ (ih t.2)
    rcases choose_filtered s w t.1 (Tuple.seen k t.2 t.1).1 with z|id
    · simp [z,active,Cost.lt,flag,ray_zero]
    rw [id]
    by_cases h : t.1 = 0
    · simp [h,ray_zero]
    simp [active,Cost.lt,flag,Nat.pos_of_ne_zero h]

variable {s : Store} {W : ℕ → Bit} {w : Mask} {N c e k : ℕ} {t : Names k}

def work (c k : ℕ) := k*(24+3*c+4*k)+1

theorem selector_le (g : Incidence s N) (r : ReadsMask N c W w)
    (small : ∀ x ∈ Tuple.names k t, x ≤ N+1) :
    (selector s w k t).2 ≤ work c k := by
  have a := (select_sum g r small).1
  have b := index_le (r := active) (c := 1) (k := k) (t := (select s w k t).1)
    (fun _ _ => le_rfl)
  simp only [selector,Cost.bind,work]
  nlinarith

theorem identifies (g : Incidence s N) (r : ReadsMask N c W w)
    (h : Candidates s N W k t) (zero : W 0 = 0) (he : e ≤ N) :
    value (dot k (signature s e k t).1 (selector s w k t).1) = W e := by
  rw [dot_select,h.complete g r (ray s e) (ray_zero s e)]
  have fix (x : Incidence.Ix N) : ray s e (Incidence.vtx x) = crossing s e (Incidence.vtx x) 1 :=
    ite_eq_right (Nat.ne_of_gt (Incidence.valid x).1)
  simp only [fix]
  rcases Nat.eq_zero_or_pos e with rfl|pos
  · simp [crossing_zero g,zero]
  exact g.recover zero ⟨pos,he⟩ ⟨le_rfl,by omega⟩

end GMP.Search.Geometry
