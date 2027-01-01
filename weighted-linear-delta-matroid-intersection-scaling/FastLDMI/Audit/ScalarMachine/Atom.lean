import FastLDMI.Execution.Number.Atom

/-!
# A numerical instruction set without a denotation parameter

This syntax carries no function, decidability instance or time argument.
Natural literals are small. Equality has four separate typed opcodes.
Membership is a read of one represented Boolean slot, see `test_fetch`.
-/

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

inductive Primitive : Type → Type → Type 1 where
  | copy {A} : Primitive A A
  | left {A B} : Primitive (A × B) A
  | right {A B} : Primitive (A × B) B
  | read {A m} : Primitive ((Fin m → A) × Fin m) A
  | test {m} : Primitive (Mask m × Fin m) Bool
  | eqIndex {m} : Primitive (Fin m × Fin m) Bool
  | eqNat : Primitive (ℕ × ℕ) Bool
  | eqBool : Primitive (Bool × Bool) Bool
  | eqRule : Primitive (Rule × Rule) Bool
  | low {A} (n : Fin 257) : Primitive A ℕ
  | flag {A} (b : Bool) : Primitive A Bool
  | tag {A} (r : Rule) : Primitive A Rule
  | plus : Primitive (ℕ × ℕ) ℕ
  | minus : Primitive (ℕ × ℕ) ℕ
  | times : Primitive (ℕ × ℕ) ℕ
  | le : Primitive (ℕ × ℕ) Bool
  | lt : Primitive (ℕ × ℕ) Bool
  | integer : Primitive ℕ ℤ
  | and : Primitive (Bool × Bool) Bool
  | or : Primitive (Bool × Bool) Bool
  | xor : Primitive (Bool × Bool) Bool
  | not : Primitive Bool Bool
  | none {A B} : Primitive A (Option B)
  | some {A} : Primitive A (Option A)
  | verts {t m} : Primitive (HeapTree t m) (Mask m)
  | edges {t m} : Primitive (HeapTree t m) (Mask m)
  | src {t m} : Primitive (HeapTree t m) (Fin m → Fin m)
  | dst {t m} : Primitive (HeapTree t m) (Fin m → Fin m)
  | shade {t m} : Primitive (HeapTree t m) (Fin m → Bool)
  | side {t m} : Primitive (HeapTree t m) (Fin m → Fin m → Bool)
  | pos {t m} : Primitive (HeapTree t m) (Fin t → Fin m)
  | len {t m} : Primitive (HeapTree t m) (Fin m → ℕ)

variable {A B : Type} {m : ℕ}

def tagNumber : Rule → Fin 4
  | .single => 0
  | .dense => 1
  | .individual => 2
  | .sparse => 3

theorem tag_correct (u v : Rule) : tagNumber u = tagNumber v ↔ u = v := by
  cases u <;> cases v <;> decide

/-- This is a graph of elementary steps. Its equalities specify the
observations, with no run-time comparison on output records or traces. -/
def fires (op : Primitive A B) : A → Evaluation B → Prop :=
  match op with
  | .copy => fun x r => r = ⟨x,[.load]⟩
  | .left => fun x r => r = ⟨x.1,[.load]⟩
  | .right => fun x r => r = ⟨x.2,[.load]⟩
  | .read => fun x r => r = ⟨x.1 x.2,[.fetch]⟩
  | .test => fun x r => (r.value = true ↔ x.2 ∈ x.1) ∧ r.events = [.fetch]
  | .eqIndex => fun x r => r = ⟨decide (x.1.val = x.2.val),[.compare]⟩
  | .eqNat => fun x r => r = ⟨decide (x.1 = x.2),[.compare]⟩
  | .eqBool => fun x r => r = ⟨decide (x.1 = x.2),[.compare]⟩
  | .eqRule => fun x r => r = ⟨decide (tagNumber x.1 = tagNumber x.2),[.compare]⟩
  | .low n => fun _ r => r = ⟨n.val,[.literal]⟩
  | .flag b => fun _ r => r = ⟨b,[.literal]⟩
  | .tag b => fun _ r => r = ⟨b,[.literal]⟩
  | .plus => fun x r => r = ⟨x.1 + x.2,[.arithmetic]⟩
  | .minus => fun x r => r = ⟨x.1 - x.2,[.arithmetic]⟩
  | .times => fun x r => r = ⟨x.1 * x.2,[.arithmetic]⟩
  | .le => fun x r => r = ⟨decide (x.1 ≤ x.2),[.compare]⟩
  | .lt => fun x r => r = ⟨decide (x.1 < x.2),[.compare]⟩
  | .integer => fun x r => r = ⟨(x : ℤ),[.arithmetic]⟩
  | .and => fun x r => r = ⟨x.1 && x.2,[.arithmetic]⟩
  | .or => fun x r => r = ⟨x.1 || x.2,[.arithmetic]⟩
  | .xor => fun x r => r = ⟨Bool.xor x.1 x.2,[.arithmetic]⟩
  | .not => fun x r => r = ⟨!x,[.arithmetic]⟩
  | .none => fun _ r => r = ⟨none,[.literal]⟩
  | .some => fun x r => r = ⟨some x,[.store]⟩
  | .verts => fun x r => r = ⟨x.verts,[.load]⟩
  | .edges => fun x r => r = ⟨x.edges,[.load]⟩
  | .src => fun x r => r = ⟨x.src,[.load]⟩
  | .dst => fun x r => r = ⟨x.dst,[.load]⟩
  | .shade => fun x r => r = ⟨x.shade,[.load]⟩
  | .side => fun x r => r = ⟨x.side,[.load]⟩
  | .pos => fun x r => r = ⟨x.pos,[.load]⟩
  | .len => fun x r => r = ⟨x.len,[.load]⟩

theorem obs_ext {p q : Evaluation A} (v : p.value = q.value) (e : p.events = q.events) :
    p = q := by
  cases p; cases q
  exact congrArg₂ Evaluation.mk v e

def Represents (s : Mask m) (bits : Fin m → Bool) : Prop :=
  ∀ i, bits i = true ↔ i ∈ s

theorem test_fetch {s : Mask m} {bits : Fin m → Bool} (h : Represents s bits)
    (i : Fin m) (r : Evaluation Bool) :
    fires .test (s,i) r ↔ fires .read (bits,i) r := by
  change ((r.value = true ↔ i ∈ s) ∧ r.events = [.fetch]) ↔ r = ⟨bits i,[.fetch]⟩
  constructor
  · rintro ⟨v,e⟩
    exact obs_ext (Bool.eq_iff_iff.mpr (v.trans (h i).symm)) e
  · rintro rfl
    exact ⟨h i,rfl⟩

def equalOp [DecidableEq A] (s : Scalar A) : Primitive (A × A) Bool :=
  match s with
  | .index => .eqIndex
  | .nat => .eqNat
  | .bool => .eqBool
  | .rule => .eqRule

def eraseAtom {f : A → B} (a : Atom f) : Primitive A B :=
  match a with
  | @Atom.eq _ _ s => equalOp s
  | .low n h => .low ⟨n,Nat.lt_succ_of_le h⟩
  | .flag b => .flag b
  | .tag b => .tag b
  | .copy => .copy
  | .left => .left
  | .right => .right
  | .read => .read
  | .test => .test
  | .plus => .plus
  | .minus => .minus
  | .times => .times
  | .le => .le
  | .lt => .lt
  | .integer => .integer
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .not => .not
  | .none => .none
  | .some => .some
  | .verts => .verts
  | .edges => .edges
  | .src => .src
  | .dst => .dst
  | .shade => .shade
  | .side => .side
  | .pos => .pos
  | .len => .len

theorem equalOp_exact [DecidableEq A] (s : Scalar A) (x : A × A) (r : Evaluation Bool) :
    fires (equalOp s) x r ↔ r = numberEq s x := by
  cases s with
  | index => simp [fires, equalOp, numberEq, Fin.val_inj]
  | rule => simp [fires, equalOp, numberEq, tag_correct]
  | _ => rfl

variable {f : A → B}

theorem atom_exact (a : Atom f) (x : A) (r : Evaluation B) :
    fires (eraseAtom a) x r ↔ r = numberAtom a x := by
  cases a with
  | eq s => exact equalOp_exact s x r
  | test =>
    have h : Represents x.1 (fun i => decide (i ∈ x.1)) := fun _ => decide_eq_true_iff
    exact test_fetch h x.2 r
  | _ => rfl

theorem atom_one (a : Atom f) (x : A) {r : Evaluation B} (h : fires (eraseAtom a) x r) :
    r.value = f x ∧ r.events.length = 1 := by
  rw [(atom_exact _ _ _).mp h]
  exact numberAtom_exact a x

end FastLDMI.Audit.ScalarMachine
