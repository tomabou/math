import FastLDMI.WindowSteps.Service

/-! Nonterminal case. The decremented depth goes straight to the children call. Table arguments are moved by reference. The bed and the tagged record each receive fresh slots. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq V] [Field K]

/-- An axis has a type-indexed shape. A slot holds its reference, not a copy
of its shape or its sequence of indices. -/
structure Handle {V : Type} (v : Axis V) : Type where
  mk ::

def Handle.get {V : Type} {v : Axis V} (_ : Handle v) : Axis V := v

def axis {V : Type} (v : Axis V) : Handle v := ⟨⟩

def pred (n : ℕ) : Trace ℕ := ⟨n-1,[.step .arithmetic]⟩

def emitBed (m : V → V) (q : V → ℤ) (B : Matrix V V K) : Trace (Bed V K) := do
  allocate
  let a ← put m
  let b ← put q
  let c ← put B
  pure ⟨a,b,c⟩

def emitFork (l : ℤ) (r : V → K) (b : Bed V K) (a : V → Twig V K) :
    Trace (Twig V K) := do
  allocate
  let _ ← put 2
  let w ← put l
  let x ← put r
  let y ← put b
  let z ← put a
  pure (.fork w x y z)

def vector {V U : Type} (v : Axis V) (s : V → U) : Trace (V → U) := do
  let i ← move (axis v)
  let x ← move s
  call (.vector i.get x)

def layer (v : Axis V) (n : ℕ) (C : Finset V) (l : ℤ) (f : V → K) (b : Bed V K)
    (a : V → Twig V K) : Trace (Twig V K) := do
  let k ← pred n
  let d ← read l
  let e ← read f
  let t ← read b
  let s ← read a
  let r ← vector v e
  let m ← vector v t.m
  let q ← vector v t.q
  let i ← move (axis v)
  let u ← move C
  let p ← move m
  let z ← move t.B
  let M ← call (.cross i.get u p z)
  let j ← move (axis v)
  let w ← move C
  let g ← move m
  let y ← put k
  let A ← move s
  let x ← call (.children j.get w g y A)
  let B ← emitBed m q M
  emitFork d r B x

omit [DecidableEq V] [Field K] in
theorem vector_eq (v : Axis V) (s : V → U) :
    (vector v s).value = (Cells.vector v s).value ∧
      (vector v s).cost = (Cells.vector v s).cost + 7 := by
  refine ⟨rfl,?_⟩
  simp only [vector,bind_cost,move_cost,call_cost,move_value,Call.run,Handle.get]
  omega

theorem layer_eq (v : Axis V) (k : ℕ) (C : Finset V) (l : ℤ) (f : V → K) (b : Bed V K)
    (a : V → Twig V K) :
    let p := layer v (k+1) C l f b a
    let q := Cells.layer v C l f b (Cells.copyAll v k a)
    p.value = q.value ∧ 5 + p.cost = q.cost := by
  refine ⟨rfl,?_⟩
  simp only [layer,emitBed,emitFork,Cells.layer,(vector_eq ..).1,(vector_eq ..).2,
    bind_cost,bind_value,pure_cost,pure_value,read_cost,read_value,
    put_cost,put_value,move_cost,move_value,
    allocate_cost,call_cost,call_value,Call.run,pred,Handle.get,Nat.add_sub_cancel]
  change 5 + (1 + _) = _ + 64
  omega

end
end FastLDMI.WindowSteps

/-! The depth test and twig dispatch are part of the old fixed charges, even though the equations for node itself add no time. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq V] [Field K]

def depth (n : ℕ) : Trace ℕ := ⟨n,[.step .load,.step .compare,.step .branch]⟩
def inspect (t : Twig V K) : Trace (Twig V K) := ⟨t,[.step .tag,.step .branch]⟩

def cutoff (V K : Type) : Trace (Twig V K) := do
  allocate
  let t ← put (Twig.point (V:=V) (K:=K))
  jump
  pure t

def pair (v : Axis V) (C : Finset V) (R J : Matrix V V K) : Trace (Twig V K) := do
  let x ← read R
  let y ← read J
  let a ← call (.rows v C x)
  let b ← call (.rows v C y)
  let _ ← put 1
  let p ← put a
  let q ← put b
  pure (.pair p q)

def node (v : Axis V) (n : ℕ) (C : Finset V) (t : Twig V K) : Trace (Twig V K) := do
  let m ← depth n
  match m with
  | 0 => cutoff V K
  | k+1 =>
    let p ← inspect t
    match p with
    | .point => put .point
    | .pair R J => pair v C R J
    | .fork l f b a => layer v (k+1) C l f b a

theorem pair_eq (v : Axis V) (C : Finset V) (R J : Matrix V V K) :
    (pair v C R J).value = (Cells.onPair v C R J).value ∧
      5 + (pair v C R J).cost = (Cells.onPair v C R J).cost := by
  refine ⟨rfl,?_⟩
  simp only [pair,Cells.onPair,bind_cost,pure_cost,put_cost,read_cost,read_value,
    call_cost,Call.run]
  change _ = _ + 16
  omega

theorem node_eq (v : Axis V) (n : ℕ) (C : Finset V) (t : Twig V K) :
    measured (node v n C t) = Cells.node v n C t := by
  cases n with
  | zero => rfl
  | succ k =>
    cases t with
    | point => rfl
    | pair R J =>
      apply measured_eq rfl
      simp only [node,bind_cost,depth,inspect,Cells.node]
      change 3 + (2 + _) = _
      rw [← Nat.add_assoc]
      exact (pair_eq v C R J).2
    | fork l f b a =>
      apply measured_eq rfl
      simp only [node,bind_cost,depth,inspect,Cells.node]
      change 3 + (2 + _) = _
      rw [← Nat.add_assoc]
      exact (layer_eq v k C l f b a).2

end
end FastLDMI.WindowSteps
