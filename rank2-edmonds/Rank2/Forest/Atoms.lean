import Rank2.Merge.Contract

/-!
# Sparse predicates for preserving evidence

An atom denotes a constant or one entry of a translated Schur table.
Finite sums of signed monomials represent local tests. We keep products
along long paths factored instead of expanding them.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit

inductive Atom (α : Type)
  | zero
  | one
  | minus
  | ref (p : α)

structure Term (α : Type) where
  neg : Bool
  factors : List α

structure Sum (α : Type) where
  terms : List (Term α)

/-- A difference or sum of two products of sparse expressions. -/
structure Test (α : Type) where
  first : List (Sum α)
  second : List (Sum α)
  negate : Bool

variable {α β K : Type} [Field K] {x : α → K}

def sign (b : Bool) : K := if b then -1 else 1

def Atom.value (x : α → K) : Atom α → K
  | .zero => 0
  | .one => 1
  | .minus => -1
  | .ref p => x p

namespace Term

def value (x : α → K) (t : Term α) : K := sign t.neg * (t.factors.map x).prod

def weight (t : Term α) := t.factors.length + 2

def invert (t : Term α) : Term α := ⟨!t.neg,t.factors⟩

def merge (a b : Term α) : Term α := ⟨xor a.neg b.neg,a.factors ++ b.factors⟩

@[simp] theorem value_invert (t : Term α) : t.invert.value x = -t.value x := by
  cases ht : t.neg <;> simp [value,invert,ht,sign]

@[simp] theorem value_merge (a b : Term α) :
    (a.merge b).value x = a.value x * b.value x := by
  cases ha : a.neg <;> cases hb : b.neg <;> simp [value,merge,ha,hb,sign]

@[simp] theorem weight_invert (t : Term α) : t.invert.weight = t.weight := rfl

theorem weight_merge (a b : Term α) : (a.merge b).weight ≤ a.weight*b.weight := by
  simp only [weight,merge,List.length_append]
  ring_nf
  omega

end Term

namespace Sum

def value (x : α → K) (a : Sum α) : K := (a.terms.map (Term.value x)).sum

def weight (a : Sum α) := (a.terms.map Term.weight).sum

def var (p : α) : Sum α := ⟨[⟨false,[p]⟩]⟩

instance : Zero (Sum α) := ⟨⟨[]⟩⟩
instance : One (Sum α) := ⟨⟨[⟨false,[]⟩]⟩⟩
instance : Neg (Sum α) := ⟨fun a => ⟨a.terms.map Term.invert⟩⟩
instance : Add (Sum α) := ⟨fun a b => ⟨a.terms ++ b.terms⟩⟩
instance : Sub (Sum α) := ⟨fun a b => a + -b⟩
instance : Mul (Sum α) :=
  ⟨fun a b => ⟨a.terms.flatMap fun t => b.terms.map (Term.merge t)⟩⟩

@[simp] theorem value_var (p : α) : (var p).value x = x p := by simp [value,var,Term.value,sign]
@[simp] theorem value_zero : (0 : Sum α).value x = 0 := rfl
@[simp] theorem value_one : (1 : Sum α).value x = 1 := by
  change value x ⟨[⟨false,[]⟩]⟩ = _
  simp [value,Term.value,sign]

@[simp] theorem value_neg (a : Sum α) : (-a).value x = -a.value x := by
  change ((a.terms.map Term.invert).map (Term.value x)).sum = _
  simp only [value,List.map_map,Function.comp_def,Term.value_invert]
  induction a.terms with
  | nil => simp
  | cons t l ih => simp [ih,add_comm]

@[simp] theorem value_add (a b : Sum α) : (a+b).value x = a.value x + b.value x := by
  change value x ⟨a.terms ++ b.terms⟩ = _
  simp [value]

@[simp] theorem value_sub (a b : Sum α) : (a-b).value x = a.value x - b.value x := by
  rw [show a-b = a+ -b from rfl,value_add,value_neg,sub_eq_add_neg]

@[simp] theorem value_mul (a b : Sum α) : (a*b).value x = a.value x * b.value x := by
  change ((a.terms.flatMap fun t => b.terms.map (Term.merge t)).map (Term.value x)).sum = _
  unfold value
  induction a.terms with
  | nil => simp
  | cons t l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons,add_mul]
    congr 1
    induction b.terms with
    | nil => simp
    | cons u q hh => simp only [List.map_cons,List.sum_cons,Term.value_merge,mul_add,hh]

@[simp] theorem weight_var (p : α) : (var p).weight = 3 := rfl
@[simp] theorem weight_zero : (0 : Sum α).weight = 0 := rfl
@[simp] theorem weight_one : (1 : Sum α).weight = 2 := rfl

@[simp] theorem weight_neg (a : Sum α) : (-a).weight = a.weight := by
  change ((a.terms.map Term.invert).map Term.weight).sum = _
  simp [weight,Function.comp_def]

@[simp] theorem weight_add (a b : Sum α) : (a+b).weight = a.weight + b.weight := by
  change weight ⟨a.terms ++ b.terms⟩ = _
  simp [weight]

@[simp] theorem weight_sub (a b : Sum α) : (a-b).weight = a.weight + b.weight := by
  rw [show a-b = a+ -b from rfl,weight_add,weight_neg]

theorem weight_mul (a b : Sum α) : (a*b).weight ≤ a.weight*b.weight := by
  change ((a.terms.flatMap fun t => b.terms.map (Term.merge t)).map Term.weight).sum ≤ _
  unfold weight
  induction a.terms with
  | nil => simp
  | cons t l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_mul]
    refine Nat.add_le_add ?_ ih
    clear ih
    induction b.terms with
    | nil => simp
    | cons u q hh =>
      simp only [List.map_cons,List.sum_cons,mul_add]
      exact Nat.add_le_add (Term.weight_merge t u) hh

end Sum
end Rank2.Forest.Circuit
