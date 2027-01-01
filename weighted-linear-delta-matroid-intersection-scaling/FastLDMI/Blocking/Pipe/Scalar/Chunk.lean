import FastLDMI.Blocking.Pipe.Scalar.RateTable

/-! Bounded scans, array-to-list conversion and concatenation with one charge per visited link. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

def front : ℕ → List V → Result (List V × List V)
  | 0,xs => ⟨([],xs),test1+produce 2⟩
  | _+1,[] => ⟨([],[]),2*test1+produce 2⟩
  | n+1,x::xs =>
    let t := front n xs
    ⟨(x::t.value.1,t.value.2),
      test1+readNode 2+arith1+callWith 2+t.cost+fields 2+push1+produce 2⟩

@[simp] theorem front_value (n : ℕ) (xs : List V) :
    (front n xs).value = (xs.take n,xs.drop n) := by
  induction n generalizing xs with
  | zero => simp [front]
  | succ n ih => cases xs <;> simp [front,ih]

theorem front_cost (n : ℕ) (xs : List V) : (front n xs).cost ≤ 32*((xs.take n).length+1) := by
  induction n generalizing xs with
  | zero => simp only [front];scalar_charges
  | succ n ih =>
    cases xs with
    | nil => simp only [front];scalar_charges
    | cons x xs =>
      have h := ih xs
      simp only [front,List.take_succ_cons,List.length_cons]
      scalar_charges

def concat : List V → List V → Result (List V)
  | [],ys => ⟨ys,test1+produce 1⟩
  | x::xs,ys =>
    let t := concat xs ys
    ⟨x::t.value,readNode 2+callWith 2+t.cost+push1+produce 1⟩

@[simp] theorem concat_value (xs ys : List V) : (concat xs ys).value = xs ++ ys := by
  induction xs <;> simp_all [concat]

theorem concat_cost (xs ys : List V) : (concat xs ys).cost ≤ 20*(xs.length+1) := by
  induction xs with
  | nil => simp only [concat];scalar_charges
  | cons x xs ih => simp only [concat,List.length_cons];scalar_charges

def walk (f : V → Result W) : List V → Result (List W)
  | [] => ⟨[],test1+produce 1⟩
  | x::xs =>
    let t := f x
    let r := walk f xs
    ⟨t.value::r.value,readNode 2+callWith 1+t.cost+callWith 2+r.cost+push1+produce 1⟩

@[simp] theorem walk_value (f : V → Result W) (xs : List V) :
    (walk f xs).value = xs.map (fun x => (f x).value) := by
  induction xs <;> simp_all [walk]

theorem walk_cost (f : V → Result W) (xs : List V) (h : ∀ x ∈ xs, (f x).cost ≤ n) :
    (walk f xs).cost ≤ xs.length*(n+25)+5 := by
  induction xs with
  | nil => simp only [walk];scalar_charges
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    have t := ih b
    simp only [walk,List.length_cons,Nat.add_mul,one_mul]
    scalar_charges

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
