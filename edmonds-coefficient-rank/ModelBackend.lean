import ModelIndexBits
import ModelWork

/-!
# A scalar implementation and its verification interface

A backend supplies closed programs for each scalar instruction, together
with a representation invariant and a verified common upper bound. At
capacity H it may assume the operands and result have height at most H.

A certificate is a program generator with a proof, valid for *every*
backend. In particular its compilation to arithmetic in K contains no
operation on elements of an extension. The correctness predicate and the
promised algorithm are specifications external to the execution.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank
open scoped Classical
open Carrier

namespace Outcome
variable {X Y : Type} {u : Outcome X} {v : Outcome Y}
  {P : X → Prop} {Q : Y → Prop} {a b h : ℕ}

structure Good (u : Outcome X) (P : X → Prop) (a h : ℕ) : Prop where
  ok : P u.value
  time : u.steps ≤ a
  height : u.peak ≤ h

theorem Good.weaken (hu : u.Good P a h) (hab : a ≤ b) : u.Good P b h :=
  ⟨hu.ok,hu.time.trans hab,hu.height⟩

theorem Good.follow (hu : u.Good P a h) (hv : v.Good Q b h) :
    (u.follow v).Good Q (a+b) h :=
  ⟨hv.ok,Nat.add_le_add hu.time hv.time,max_le hu.height hv.height⟩

theorem Good.pay (hu : u.Good P a h) (n : ℕ) : (u.pay n).Good P (a+n) h :=
  ⟨hu.ok,Nat.add_le_add_right hu.time n,hu.height⟩

theorem good_tick {x : X} (hx : P x) (ha : 1 ≤ a) : (tick x).Good P a h :=
  ⟨hx,ha,Nat.zero_le _⟩

end Outcome

/-- A program over K on concrete scalar values R implementing field F. -/
structure Backend (F K R : Type) [Field F] [Height F] [Field K] [Height K] where
  cap : ℕ
  scale : ℕ
  positive : 1 ≤ scale
  peak : ℕ
  repr : F → R → Prop
  zero : Code K Unit R
  one : Code K Unit R
  unary : UnOp → Code K R R
  binary : BinOp → Code K (R × R) R
  test : Code K R Bool
  gauge : Gauge R
  zero_safe : zero.Safe .blank gauge
  one_safe : one.Safe .blank gauge
  unary_safe (op : UnOp) : (unary op).Safe gauge gauge
  binary_safe (op : BinOp) : (binary op).Safe (gauge.prod gauge) gauge
  test_safe : test.Safe gauge .blank
  zero_work : zero.work ≤ scale
  one_work : one.work ≤ scale
  unary_work (op : UnOp) : (unary op).work ≤ scale
  binary_work (op : BinOp) : (binary op).work ≤ scale
  test_work : test.work ≤ scale
  zero_ok : (zero.run ()).Good (repr 0) scale peak
  one_ok : (one.run ()).Good (repr 1) scale peak
  unary_ok (op : UnOp) {x : F} {u : R} : repr x u → ht x ≤ cap →
    ((unary op).run u).Good (repr (op.apply x)) scale peak
  binary_ok (op : BinOp) {x y : F} {u v : R} : repr x u → repr y v →
    ht x ≤ cap → ht y ≤ cap → ht (op.apply x y) ≤ cap →
    ((binary op).run (u,v)).Good (repr (op.apply x y)) scale peak
  test_ok {x : F} {u : R} : repr x u → ht x ≤ cap →
    (test.run u).Good (Eq (decide (x = 0))) scale peak

/-- Identity representation, also used for the rational specialization. -/
def direct (F : Type) [Field F] [Height F] (H : ℕ) : Backend F F F where
  cap := H
  scale := 1
  positive := le_rfl
  peak := H
  repr := Eq
  zero := .zero
  one := .one
  unary := .unary
  binary := .binary
  test := .isZero
  gauge := .blank
  zero_safe := .zero
  one_safe := .one
  unary_safe := Code.Safe.unary
  binary_safe := Code.Safe.binary
  test_safe := .isZero
  zero_work := le_rfl
  one_work := le_rfl
  unary_work _ := le_rfl
  binary_work _ := le_rfl
  test_work := le_rfl
  zero_ok := ⟨rfl,le_rfl,Nat.zero_le _⟩
  one_ok := ⟨rfl,le_rfl,Nat.zero_le _⟩
  unary_ok := by
    intro op x u e h
    subst u
    refine ⟨rfl,le_rfl,max_le h ?_⟩
    cases op
    · exact (ht_neg x).le.trans h
    · exact (ht_inv x).trans h
  binary_ok := by
    intro op x y u v e g hx hy hz
    subst u v
    exact ⟨rfl,le_rfl,max_le (max_le hx hy) hz⟩
  test_ok := by
    intro x u e h
    subst u
    exact ⟨rfl,le_rfl,h⟩

variable {F K R X Y : Type} [Field F] [Height F] [Field K] [Height K]
  [Carrier F X] [Carrier F Y]

/-- Syntactic absence of field instructions, including instructions in
unchosen branches and empty loop bodies. Indexed loops and access to a
single cell are still allowed. -/
def Code.NoField {K : Type} : {X Y : Type} → Code K X Y → Prop
  | _, _, .zero | _, _, .one | _, _, .unary _ | _, _, .binary _ | _, _, .isZero => False
  | _, _, .arg | _, _, .fst | _, _, .snd | _, _, .absent | _, _, .present
  | _, _, .bit _ | _, _, .literal _ | _, _, .index _ | _, _, .val
  | _, _, .num _ | _, _, .cmp _
  | _, _, @Code.eqIndex _ _ _ix | _, _, @Code.read _ _ _ _ix | _, _, @Code.getM _ _ _ _ _ix _iy => True
  | _, _, .closed p | _, _, @Code.tab _ _ _ _ _ft _ix p
  | _, _, @Code.mat _ _ _ _ _ _ft _gt _ix _iy p | _, _, @Code.scan _ _ _ _ _ft _ix p => p.NoField
  | _, _, .seq p q | _, _, .loop _ p q => p.NoField ∧ q.NoField
  | _, _, .two p q r | _, _, .branch p q r | _, _, .optCase p q r
  | _, _, @Code.fold _ _ _ _ _ix p q r =>
      p.NoField ∧ q.NoField ∧ r.NoField
  | _, _, .three p q r s => p.NoField ∧ q.NoField ∧ r.NoField ∧ s.NoField

structure Backend.NoField (A : Backend F K R) : Prop where
  zero : A.zero.NoField
  one : A.one.NoField
  unary (op : UnOp) : (A.unary op).NoField
  binary (op : BinOp) : (A.binary op).NoField
  test : A.test.NoField

theorem Backend.units (A : Backend F K R) (n : ℕ) : n ≤ n * A.scale :=
  Nat.le_mul_of_pos_right _ A.positive

/-- A verified implementation at one representation. -/
structure Impl (A : Backend F K R) (P : X → Prop) (f : X → Y) (b : ℕ) where
  code : Code K (Box F X R) (Box F Y R)
  noField : A.NoField → code.NoField
  safe : code.Safe (measure F X A.gauge) (measure F Y A.gauge)
  work_le : code.work ≤ b * A.scale
  spec : b ≤ A.cap → ∀ x, P x → ∀ u, rel A.repr x u →
    (code.run u).Good (rel A.repr (f x)) (b * A.scale) A.peak

/-- Uniform implementation independent of the concrete scalar type. -/
structure Cert (F : Type) [Field F] [Height F] {X Y : Type} [Carrier F X] [Carrier F Y]
    (P : X → Prop) (f : X → Y) (b : ℕ) where
  lower : ∀ {K R : Type} [Field K] [Height K] (A : Backend F K R), Impl A P f b

namespace Cert
variable {P Q : X → Prop} {f g : X → Y} {a b : ℕ}

def weaken (h : Cert F P f a) (le : a ≤ b) : Cert F P f b where
  lower A := ⟨(h.lower A).code,
      (h.lower A).noField,
      (h.lower A).safe,
      (h.lower A).work_le.trans (Nat.mul_le_mul_right _ le),by
    intro hc x hx u hu
    exact ((h.lower A).spec (le.trans hc) x hx u hu).weaken (Nat.mul_le_mul_right _ le)⟩

def restrict (h : Cert F P f a) (imp : ∀ x, Q x → P x) : Cert F Q f a where
  lower A := ⟨(h.lower A).code,
      (h.lower A).noField,
      (h.lower A).safe,(h.lower A).work_le,
    fun hc x hx => (h.lower A).spec hc x (imp x hx)⟩

def congr (h : Cert F P f a) (e : ∀ x, P x → f x = g x) : Cert F P g a where
  lower A := ⟨(h.lower A).code,
      (h.lower A).noField,
      (h.lower A).safe,(h.lower A).work_le,by
    intro hc x hx u hu
    rw [← e x hx]
    exact (h.lower A).spec hc x hx u hu⟩

end Cert
end BoundedRank
