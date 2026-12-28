import GMP.Time.Search.MiniSensor
import Mathlib.Tactic.Tauto

/-!
# Logical operations on relations indexed by current vertices
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Gate := Prop → Prop → Prop

def different (p q : Prop) : Prop := ¬ (p ↔ q)

def xor (z : Request) :=
  Cost.bind (either z) fun a =>
  Cost.bind (both z) fun b =>
  exclude (z.1,a,b)

theorem xor_expr : Expr Bit xor := by certify_cost [either_expr,both_expr,exclude_expr]

theorem xor_cost (z : Request) : (xor z).2 = 20 := rfl

structure Operator (f : Gate) where
  applyOp : Request → Run ℕ
  check : Expr Bit applyOp
  cost : ∀ z, (applyOp z).2 ≤ 20
  strict : ¬ f False False
  reads : ∀ {k a b t R S}, Kit.Valid k t → Represents k a R → Represents k b S →
    Represents k (applyOp (t,a,b)).1 (fun i j => f (R i j) (S i j))

namespace Operator

def union : Operator Or :=
  ⟨either,either_expr,fun _ => show 6 ≤ 20 by decide,by simp,fun g a b => g.either a b⟩

def intersection : Operator And :=
  ⟨both,both_expr,fun _ => show 6 ≤ 20 by decide,by simp,fun g a b => g.both a b⟩

def subtract : Operator (fun p q => p ∧ ¬q) :=
  ⟨exclude,exclude_expr,fun _ => show 6 ≤ 20 by decide,by simp,fun g a b => g.exclude a b⟩

def parity : Operator different where
  applyOp := xor
  check := xor_expr
  cost := fun _ => le_rfl
  strict := by simp [different]
  reads := by
    intro k a b t R S g u v
    apply (g.exclude (g.either u v) (g.both u v)).congr
    intro i _ j _
    unfold different subR orR andR
    tauto

variable {E : Type} {f : Gate} {R S : Predicate E} {n k a b : ℕ}
    {t : Kit} {z : Entries E}

theorem relate (o : Operator f) (g : Kit.Valid k t)
    (u : Represents k a (Mini.relate R n z)) (v : Represents k b (Mini.relate S n z)) :
    Represents k (o.applyOp (t,a,b)).1 (Mini.relate (fun x y => f (R x y) (S x y)) n z) := by
  apply (o.reads g u v).congr
  intro i _ j _
  unfold Mini.relate
  by_cases hi : i < n <;> by_cases hj : j < n <;> simp [hi,hj,o.strict]

end Operator

end GMP.Search.Mini

