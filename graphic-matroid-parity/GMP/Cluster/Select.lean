import GMP.Cluster.Tuple
import GMP.Shell.Fill

/-!
# Selecting distinct odd vertices of a region

The mask is evaluated only on incident ranks of valid candidates.
Its input zero is the padding rank, where every path is empty. A
repeated vertex is retained only at its last occurrence.
-/

namespace GMP.Cluster

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell GMP.Queries.Digit

abbrev Mask := ℕ → Run Bool

def value (p : Run Bool) := flag (p.1 = true)

def ReadsMask (N c : ℕ) (W : ℕ → Bit) (w : Mask) :=
  ∀ e ≤ N, value (w e) = W e ∧ (w e).2 ≤ c

def sample (s : Store) (w : Mask) (x : ℕ) :=
  Cost.bind (links s x) fun p =>
  Cost.bind (w p.1) fun a =>
  Cost.bind (w p.2.1) fun b =>
  Cost.bind (w p.2.2) fun c =>
  Cost.bind (xor a b) fun d =>
  xor d c

def choose (s : Store) (w : Mask) (x : ℕ) (seen : Bool) :=
  branch (Cost.eq x 0) (fun _ => ret 0) fun _ =>
  branch (ret seen) (fun _ => ret 0) fun _ =>
  branch (sample s w x) (fun _ => ret x) (fun _ => ret 0)

def select (s : Store) (w : Mask) : (k : ℕ) → Names k → Run (Names k)
  | 0, _ => ret ()
  | k+1, t =>
    Cost.bind (Tuple.seen k t.2 t.1) fun seen =>
    Cost.bind (choose s w t.1 seen) fun i =>
    Cost.bind (select s w k t.2) fun out =>
    ret (i,out)

section Syntax
variable {F E : Type} [Field F] [DecidableEq F]
    {s : E → Store} {w : E → Mask}

theorem exprSample (v : View F s) (r : Reads F w) :
    Reads F (fun z => sample (s z) (w z)) := by
  unfold Reads at *
  unfold sample
  apply letExpr
  · exact .read (.pair .index (.pair .index .index))
      (.snd (.snd (.fst (.comp (.fst .arg) v)))) (.snd .arg)
      (.lit (.pair .index (.pair .index .index)) (0,0,0))
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.fst (.snd .arg))) r
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst .arg))) (.fst (.snd (.snd (.fst .arg))))) r
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst (.fst .arg))))
      (.snd (.snd (.snd (.fst (.fst .arg)))))) r
  certify_cost

theorem exprChoose (v : View F s) (r : Reads F w) :
    Expr F (fun z : E × ℕ × Bool => choose (s z.1) (w z.1) z.2.1 z.2.2) := by
  unfold choose
  have sampleRead := exprSample v r
  unfold Reads at sampleRead
  apply Expr.branch
  · certify_cost
  · certify_cost
  apply Expr.branch
  · certify_cost
  · certify_cost
  exact .branch (.input (.pair (.fst .arg) (.fst (.snd .arg))) sampleRead)
    (.value .index (.fst (.snd .arg))) (.value .index (.lit .index 0))

theorem exprSelect (v : View F s) (r : Reads F w) (k : ℕ) :
    Expr F (fun z : E × Names k => select (s z.1) (w z.1) k z.2) := by
  induction k with
  | zero => exact .value .unit (.lit .unit ())
  | succ k ih =>
    unfold select
    apply letExpr
    · exact .input (.pair (.snd (.snd .arg)) (.fst (.snd .arg))) (Tuple.exprSeen k)
    apply letExpr
    · exact .input (.pair (.fst (.fst .arg))
        (.pair (.fst (.snd (.fst .arg))) (.snd .arg))) (exprChoose v r)
    apply letExpr
    · exact .input (.pair (.fst (.fst (.fst .arg))) (.snd (.snd (.fst (.fst .arg))))) ih
    exact .value (Tuple.scalar .index (k+1)) (.pair (.snd (.fst .arg)) (.snd .arg))

end Syntax

variable {s : Store} {W : ℕ → Bit} {w : Mask} {N c x : ℕ}

theorem xor_value (a b : Bool) :
    value (xor a b) = flag (a = true) + flag (b = true) := by
  cases a <;> cases b <;> simp [value,xor,flag,branch,ret,neg,CharTwo.add_self_eq_zero]

theorem sample_spec (g : Incidence s N) (h : ReadsMask N c W w) (hx : Valid (N+1) x) :
    value (sample s w x) = odd s W x ∧ (sample s w x).2 ≤ 10 + 3*c := by
  let p := (links s x).1
  obtain ⟨a,ca⟩ := h p.1 (g.port _ hx _ (.inl rfl))
  obtain ⟨b,cb⟩ := h p.2.1 (g.port _ hx _ (.inr (.inl rfl)))
  obtain ⟨d,cd⟩ := h p.2.2 (g.port _ hx _ (.inr (.inr rfl)))
  have c₁ := (xor_spec (w p.1).1 (w p.2.1).1).2
  have c₂ := (xor_spec (xor (w p.1).1 (w p.2.1).1).1 (w p.2.2).1).2
  constructor
  · change value (xor (xor (w p.1).1 (w p.2.1).1).1 (w p.2.2).1) = _
    have ab := xor_value (w p.1).1 (w p.2.1).1
    exact (xor_value _ _).trans (congrArg₂ (· + ·) (ab.trans (congrArg₂ (· + ·) a b)) d)
  change 1+((w p.1).2+((w p.2.1).2+((w p.2.2).2+
    ((xor (w p.1).1 (w p.2.1).1).2+
      (xor (xor (w p.1).1 (w p.2.1).1).1 (w p.2.2).1).2+1)+1)+1)+1)+1 ≤ _
  omega

theorem choose_spec (g : Incidence s N) (h : ReadsMask N c W w) (hx : x ≤ N+1)
    (b : Bool) (f : ℕ → Bit) (zero : f 0 = 0) :
    f (choose s w x b).1 = (if b then 0 else f x * odd s W x) ∧
    (choose s w x b).2 ≤ 14+3*c := by
  by_cases xz : x = 0
  · subst x
    cases b <;> simp [choose,branch,Cost.eq,ret,zero] <;> omega
  obtain ⟨eq,t⟩ := sample_spec g h (show Valid (N+1) x from ⟨by omega,hx⟩)
  rw [← eq]
  cases b <;> cases hit : (sample s w x).1 <;>
    simp [choose,branch,Cost.eq,ret,xz,zero,hit,value,flag] <;> omega

end GMP.Cluster
