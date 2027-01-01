import FastLDMI.Audit.SheetLease.Access

/-! # Retaining the static type indices in a first-order call record

The type parameter of an axis lives in a higher universe. Store its syntax
and an erased typing derivation instead. No machine operation inspects this
record: it names the actual static arguments of a call for the observer. -/
open LDMI
namespace FastLDMI.Audit.SheetLease
noncomputable section

inductive Tree
  | leaf (n : ℕ) (c : Coefficients)
  | fork (a b : Tree)

def Tree.key : Tree → Type
  | .leaf n _ => Fin n
  | .fork a b => a.key ⊕ b.key

def Tree.axes : (x : Tree) → Axis x.key
  | .leaf n c => Axis.fin n c
  | .fork a b => Axis.sum a.axes b.axes

abbrev Descriptor (V : Type) := {x : Tree // x.key = V}

namespace Descriptor
variable {V W : Type}

def get (p : Descriptor V) : Axis V := p.2 ▸ p.1.axes

def pair (p : Descriptor V) (q : Descriptor W) : Descriptor (V ⊕ W) :=
  ⟨.fork p.1 q.1,congrArg₂ Sum p.2 q.2⟩

theorem get_pair (p : Descriptor V) (q : Descriptor W) :
    get (pair p q) = Axis.sum (get p) (get q) := by
  obtain ⟨t,rfl⟩ := p
  obtain ⟨u,rfl⟩ := q
  rfl

def save : {V : Type} → Axis V → Descriptor V
  | _,.fin n c => ⟨.leaf n c,rfl⟩
  | _,.sum v w => pair (save v) (save w)

theorem restore (v : Axis V) : get (save v) = v := by
  induction v with
  | fin => rfl
  | sum _ _ v w => rw [save,get_pair,v,w]

end Descriptor
end
end FastLDMI.Audit.SheetLease
