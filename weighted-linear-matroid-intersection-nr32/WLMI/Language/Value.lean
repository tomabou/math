import WLMI.Language.Model

/-!
# Runtime values of the common syntax
The two scalar sorts are distinguished even if the field is ℝ.
An array of colored entries is an array of pairs. Changing between
the two index conventions needs no traversal.
-/
noncomputable section
namespace WLMI.Twin

inductive Value (K : Type u) : Type u
  | unit
  | nat (x : ℕ)
  | int (x : ℤ)
  | bit (x : Bool)
  | real (x : ℝ)
  | field (x : K)
  | prod (x y : Value K)
  | empty
  | full (x : Value K)
  | left (x : Value K)
  | right (x : Value K)
  | stack (xs : List (Value K))
  | array {n : ℕ} (cells : Fin n → Value K)

variable {A A' B B' D K : Type}

class Plain (A : Type) where
  repr : {K : Type} → A → Value K

instance : Plain Unit := ⟨fun _ => .unit⟩
instance : Plain Bool := ⟨.bit⟩
instance : Plain ℕ := ⟨.nat⟩
instance : Plain ℤ := ⟨.int⟩
instance : Plain ℝ := ⟨.real⟩
instance {n : ℕ} : Plain (Fin n) := ⟨fun i => .nat i.val⟩

class Cells (D : Type) where
  repr : {K : Type} → (D → Value K) → Value K

instance {n : ℕ} : Cells (Fin n) := ⟨.array⟩
instance {n : ℕ} : Cells (Fin n × Bool) :=
  ⟨fun f => .array fun i => .prod (f (i,false)) (f (i,true))⟩

/-- A logical relation with a description of the left representation.
Only the proof of simulation uses the representation function. -/
structure Link (A B : Type) where
  rel : A → B → Prop
  repr : {K : Type} → A → Value K

instance : CoeFun (Link A B) fun _ => A → B → Prop := ⟨Link.rel⟩

def same {A : Type} [Plain A] : Link A A := ⟨Eq,Plain.repr⟩

/-- This cast appears solely in the proof's account of the representation.
It reduces to the identity for the actual scalar type. -/
def includeScalar (A K : Type) (x : A) : Value K := by
  classical
  exact if h : A = K then .field (cast h x) else .unit

@[simp] theorem includeScalar_self (x : A) : includeScalar A A x = .field x := by
  simp [includeScalar]

def base (R : A → B → Prop) : Link A B := ⟨R, fun {K} => includeScalar A K⟩

def pair (I : Link A A') (J : Link B B') : Link (A × B) (A' × B') :=
  ⟨fun x y => I x.1 y.1 ∧ J x.2 y.2,fun x => .prod (I.repr x.1) (J.repr x.2)⟩

def vec (D : Type) [Cells D] (I : Link A A') : Link (D → A) (D → A') :=
  ⟨fun x y => ∀ i, I (x i) (y i),fun x => Cells.repr fun i => I.repr (x i)⟩

def sum (I : Link A A') (J : Link B B') : Link (A ⊕ B) (A' ⊕ B') :=
  ⟨Sum.LiftRel I J, Sum.elim (fun a => .left (I.repr a)) (fun b => .right (J.repr b))⟩

def opt (I : Link A A') : Link (Option A) (Option A') :=
  ⟨Option.Rel I,fun x => match x with
    | none => .empty
    | some a => .full (I.repr a)⟩

def stack (I : Link A A') : Link (List A) (List A') :=
  ⟨List.Forall₂ I, fun x => .stack (x.map I.repr)⟩

end WLMI.Twin
