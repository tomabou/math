import Init

/-! A prefix code over words. Each decoder returns the unused tail.
There is no arithmetic pairing of whole arrays into a single number. -/
set_option autoImplicit false
namespace Rank2.Device.Serialize

structure Packet (α : Type) where
  put : α → List Nat → List Nat
  get : List Nat → Option (α × List Nat)
  valid : ∀ x t, get (put x t) = some (x,t)

attribute [simp] Packet.valid

namespace Packet
variable {α β : Type} {n : Nat}

def unit : Packet Unit where
  put _ t := t
  get t := some ((),t)
  valid := by intro x t; rfl

def int : Packet Int where
  put
    | .ofNat n, t => 0::n::t
    | .negSucc n, t => 1::n::t
  get
    | 0::n::t => some (.ofNat n,t)
    | 1::n::t => some (.negSucc n,t)
    | _ => none
  valid := by intro x t; cases x <;> rfl

def fin (n : Nat) : Packet (Fin n) where
  put x t := x.val::t
  get
    | [] => none
    | x::t => if h : x < n then some (⟨x,h⟩,t) else none
  valid := by intro x t; simp [x.isLt]

def pair (p : Packet α) (q : Packet β) : Packet (α × β) where
  put x t := p.put x.1 (q.put x.2 t)
  get t := do
    let (a,t) ← p.get t
    let (b,t) ← q.get t
    return ((a,b),t)
  valid := by
    rintro ⟨x,y⟩ t
    simp

def sum (p : Packet α) (q : Packet β) : Packet (Sum α β) where
  put
    | .inl x,t => 0::p.put x t
    | .inr y,t => 1::q.put y t
  get
    | 0::t => (p.get t).map fun (x,t) => (.inl x,t)
    | 1::t => (q.get t).map fun (y,t) => (.inr y,t)
    | _ => none
  valid := by intro x t;cases x <;> simp

def option (p : Packet α) : Packet (Option α) where
  put
    | none,t => 0::t
    | some x,t => 1::p.put x t
  get
    | 0::t => some (none,t)
    | 1::t => (p.get t).map fun (x,t) => (some x,t)
    | _ => none
  valid := by intro x t;cases x <;> simp

def many (p : Packet α) : List α → List Nat → List Nat
  | [],t => t
  | x::l,t => p.put x (p.many l t)

def collect (p : Packet α) :
    (n : Nat) → List Nat → Option ({l : List α // l.length = n} × List Nat)
  | 0,t => some (⟨[],rfl⟩,t)
  | n+1,t => do
    let (x,t) ← p.get t
    let (l,t) ← p.collect n t
    return (⟨x::l.val,by simp [l.property]⟩,t)

theorem collect_many (p : Packet α) (l : List α) (h : l.length = n) (t : List Nat) :
    p.collect n (p.many l t) = some (⟨l,h⟩,t) := by
  subst n
  induction l with
  | nil => rfl
  | cons x l ih => simp [many,collect,ih]

def vector (p : Packet α) (n : Nat) : Packet (Vector α n) where
  put x t := p.many x.toList t
  get t := do
    let (l,t) ← p.collect n t
    return (⟨l.val.toArray,by simp [l.property]⟩,t)
  valid := by
    intro x t
    rw [collect_many p x.toList Vector.length_toList]
    rfl

def finish (p : Packet α) (l : List Nat) : Option α := do
  let (a,t) ← p.get l
  if t.isEmpty then return a else none

@[simp] theorem finish_put (p : Packet α) (x : α) : p.finish (p.put x []) = some x := by
  simp [finish]

end Packet
end Rank2.Device.Serialize
