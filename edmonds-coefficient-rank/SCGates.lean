import ModelBackend
import SCBits
import Mathlib.Algebra.Field.ZMod

/-!
# Boolean circuits in the closed arithmetic language

The sublanguage permits bit literals and branches, pairing and projections,
and sequential composition. Even the unit value must be constructed.
There is no natural-number opcode or scalar-field opcode in this fragment.
A pair is a pair of handles. Accessing a particular bit of a nested word
requires all intervening projections.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Binary

local instance : Height (ZMod 2) := trivialHeight (ZMod 2)

variable {X Y Z : Type}

inductive Gates : {X Y : Type} → Code (ZMod 2) X Y → Prop
  | arg {X : Type} : Gates (.arg (X := X))
  | unit {X : Type} : Gates (.closed (X := X) .arg)
  | bit {X : Type} (b : Bool) : Gates (.bit (X := X) b)
  | fst {X Y : Type} : Gates (.fst (X := X) (Y := Y))
  | snd {X Y : Type} : Gates (.snd (X := X) (Y := Y))
  | seq {X Y Z : Type} {p : Code (ZMod 2) X Y} {q : Code (ZMod 2) Y Z} :
      Gates p → Gates q → Gates (.seq p q)
  | pair {X Y Z : Type} {p : Code (ZMod 2) X Y} {q : Code (ZMod 2) X Z} :
      Gates p → Gates q → Gates (.two p q .arg)
  | branch {X Y : Type} {p : Code (ZMod 2) X Bool} {q r : Code (ZMod 2) X Y} :
      Gates p → Gates q → Gates r → Gates (.branch p q r)

theorem Gates.noIndex {p : Code (ZMod 2) X Y} (h : Gates p) (x : X) :
    p.indexPeak x = 0 := by
  induction h <;> simp_all [Code.indexPeak]

/-- A checked circuit, with its extensional function and a worst-case bound. -/
structure Circuit (f : X → Y) (a : ℕ) where
  code : Code (ZMod 2) X Y
  gates : Gates code
  work_le : code.work ≤ a
  spec (x : X) : (code.run x).Good (Eq (f x)) a 0

namespace Circuit

variable {a b c w : ℕ} {f g : X → Y}

theorem safe (h : Circuit f a) (gx : Gauge X) : h.code.Safe gx .blank := by
  intro x n _
  exact ⟨(h.gates.noIndex x).le.trans (Nat.zero_le _),trivial⟩

theorem good (h : Circuit f a) {x : X} {P : Y → Prop} (ok : P (f x)) :
    (h.code.run x).Good P a 0 :=
  ⟨(h.spec x).ok ▸ ok,(h.spec x).time,(h.spec x).height⟩

def weaken (h : Circuit f a) (hab : a ≤ b) : Circuit f b :=
  ⟨h.code,h.gates,h.work_le.trans hab,fun x => (h.spec x).weaken hab⟩

def congr (h : Circuit f a) (e : ∀ x, f x = g x) : Circuit g a :=
  ⟨h.code,h.gates,h.work_le,fun x => by rw [← e x]; exact h.spec x⟩

def arg (X : Type) : Circuit (fun x : X => x) 1 :=
  ⟨.arg,.arg,le_rfl,fun _ => Outcome.good_tick rfl le_rfl⟩

def unit (X : Type) : Circuit (fun _ : X => ()) 1 :=
  ⟨.closed .arg,.unit,le_rfl,fun _ => Outcome.good_tick rfl le_rfl⟩

def bit (b : Bool) : Circuit (fun _ : X => b) 1 :=
  ⟨.bit b,.bit b,le_rfl,fun _ => Outcome.good_tick rfl le_rfl⟩

def feed {g : Y → Z} (h : Circuit f a) (k : Circuit g b) :
    Circuit (fun x => g (f x)) (a+b) := by
  refine ⟨.seq h.code k.code,.seq h.gates k.gates,Nat.add_le_add h.work_le k.work_le,?_⟩
  intro x
  rw [Code.run]
  exact (h.spec x).follow (k.good (x := (h.code.run x).value) (congrArg _ (h.spec x).ok))

def pair {g : X → Z} (h : Circuit f a) (k : Circuit g b) :
    Circuit (fun x => (f x,g x)) (a+b+1) := by
  refine ⟨.two h.code k.code .arg,.pair h.gates k.gates,
    Nat.succ_le_succ (Nat.add_le_add h.work_le k.work_le),?_⟩
  intro x
  rw [Code.run]
  exact ((h.spec x).follow (k.spec x)).follow
    (Outcome.good_tick (Prod.ext (h.spec x).ok (k.spec x).ok) le_rfl)

def fst {f : X → Y × Z} (h : Circuit f a) : Circuit (fun x => (f x).1) (a+1) :=
  h.feed ⟨.fst,.fst,le_rfl,fun _ => Outcome.good_tick rfl le_rfl⟩

def snd {f : X → Y × Z} (h : Circuit f a) : Circuit (fun x => (f x).2) (a+1) :=
  h.feed ⟨.snd,.snd,le_rfl,fun _ => Outcome.good_tick rfl le_rfl⟩

def branch {t : X → Bool} (cond : Circuit t c) (h : Circuit f a) (k : Circuit g b) :
    Circuit (fun x => if t x then f x else g x) (c + (a+b) + 1) := by
  refine ⟨.branch cond.code h.code k.code,.branch cond.gates h.gates k.gates,?_,?_⟩
  · rw [Code.work,Nat.add_assoc _ h.code.work]
    exact Nat.succ_le_succ (Nat.add_le_add cond.work_le (Nat.add_le_add h.work_le k.work_le))
  intro x
  rw [Code.run]
  rw [← (cond.spec x).ok]
  split
  · exact ((cond.spec x).follow ((h.spec x).weaken (Nat.le_add_right a b))).pay 1
  · exact ((cond.spec x).follow ((k.spec x).weaken (Nat.le_add_left b a))).pay 1

def iterate {f : X → X} (h : Circuit f a) : (n : ℕ) → Circuit (f^[n]) (1+n*a)
  | 0 => (arg X).weaken (by simp)
  | n+1 => (h.feed (h.iterate n)).weaken (by rw [Nat.succ_mul]; omega)

def unary (op : Bool → Bool) {t : X → Bool} (h : Circuit t a) :
    Circuit (fun x => op (t x)) (a+3) :=
  (h.branch (bit (op true)) (bit (op false))).congr (fun x => by cases t x <;> rfl)

def binary (op : Bool → Bool → Bool) {s t : X → Bool} (h : Circuit s a) (k : Circuit t b) :
    Circuit (fun x => op (s x) (t x)) (a+((b+3)+(b+3))+1) := by
  have p := h.branch (unary (op true) k) (unary (op false) k)
  exact p.congr (g := fun x => op (s x) (t x)) (fun x => by cases e : s x <;> simp [e])

def ternary (op : Bool → Bool → Bool → Bool) {s t u : X → Bool}
    (h : Circuit s a) (k : Circuit t b) (l : Circuit u c) :
    Circuit (fun x => op (s x) (t x) (u x)) (a+((b+((c+3)+(c+3))+1)+(b+((c+3)+(c+3))+1))+1) := by
  have p := h.branch (binary (op true) k l) (binary (op false) k l)
  exact p.congr (g := fun x => op (s x) (t x) (u x)) (fun x => by cases e : s x <;> simp [e])

def head {f : X → Bits (w+1)} (h : Circuit f a) :
    Circuit (fun x => low (f x)) (a+1) :=
  fst (Y := Bool) (Z := Bits w) h

def tail {f : X → Bits (w+1)} (h : Circuit f a) :
    Circuit (fun x => high (f x)) (a+1) :=
  snd (Y := Bool) (Z := Bits w) h

def cons {s : X → Bool} {t : X → Bits w} (h : Circuit s a) (k : Circuit t b) :
    Circuit (fun x => put (s x) (t x)) (a+b+1) :=
  h.pair k

end Circuit
end BoundedRank.Binary
