import GMP.Near.Visit.First
import GMP.Near.Typed.Routes

/-!
# The scalar path mask of a fixed row
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Cost GMP.Shell GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

def mask (s : Store) : (k : ℕ) → Pairs k → Mask
  | 0, _ => fun _ => ret false
  | k+1, p => fun i =>
    Cost.bind (Cluster.path s i p.1.1 p.1.2) fun a =>
    Cost.bind (mask s k p.2 i) fun b =>
    Cluster.xor a b

def bits (a b : Bool) := if a then !b else b

def direct (k : ℕ) (z : (Store × Pairs k) × ℕ) := (mask z.1.1 k z.1.2 z.2).1

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

theorem exprMask (k : ℕ) : Reads F (fun z : Store × Pairs k => mask z.1 k z.2) := by
  induction k with
  | zero => exact .value .bit (.lit .bit false)
  | succ k ih =>
    change Expr F (fun z : (Store × Pairs (k+1)) × ℕ =>
      Cost.bind (Cluster.path z.1.1 z.2 z.1.2.1.1 z.1.2.1.2) fun a =>
      Cost.bind (mask z.1.1 k z.1.2.2 z.2) fun b =>
      Cluster.xor a b)
    apply letExpr
    · exact .input (.pair (.fst (.fst .arg)) (.pair (.snd .arg) (.fst (.snd (.fst .arg))))) exprPath
    apply letExpr
    · exact .input (.pair (.pair (.fst (.fst (.fst .arg))) (.snd (.snd (.fst (.fst .arg)))))
        (.snd (.fst .arg))) ih
    unfold Cluster.xor
    certify_cost

def directFormula (k : ℕ) : Formula F (direct k) :=
  Formula.lift (exprMask (F := F) k)

end Syntax

theorem bits_eq (a b : Bool) : flag (bits a b = true) = flag (a = true) + flag (b = true) :=
  by cases a <;> cases b <;> simp [bits,flag,CharTwo.add_self_eq_zero]

theorem mask_spec (s : Store) (k : ℕ) (p : Pairs k) (i : ℕ) :
    value (mask s k p i) = evaluate s p i ∧ (mask s k p i).2 ≤ 20*k := by
  unfold evaluate
  induction k with
  | zero => simp [mask,value,ret,Tuple.sum,flag]
  | succ k ih =>
    obtain ⟨eq,c⟩ := ih p.2
    have matchPath : value (Cluster.path s i p.1.1 p.1.2) = onPair s i p.1 := by
      simp only [value,onPair,crossing,(path_spec _ _ _ _).1]
    have pc := (path_spec s i p.1.1 p.1.2).2
    have xc := (xor_spec (Cluster.path s i p.1.1 p.1.2).1 (mask s k p.2 i).1).2
    constructor
    · simp only [mask,Cost.bind_val,value,Tuple.sum]
      exact (xor_value _ _).trans (congrArg₂ (· + ·) matchPath eq)
    simp only [mask,Cost.bind_cost]
    omega

theorem direct_eq (s : Store) (k : ℕ) (p : Pairs k) (i : ℕ) :
    flag (direct k ((s,p),i) = true) = evaluate s p i :=
  (mask_spec s k p i).1

theorem reads (s : Store) (k : ℕ) (p : Pairs k) (N : ℕ) :
    ReadsMask N (20*k) (evaluate s p) (mask s k p) :=
  fun i _ => mask_spec _ _ _ i

end GMP.Near.Codec
