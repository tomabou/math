import NR53.SlotRunWrite
import NR53.SlotRunMix

/-! Represent each selector table by a persistent vector of the extension events that created it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

abbrev Token := (Pointer × Pointer) × ℕ × Mem ℕ
namespace Token
def root (t : Token) := t.1.1
def head (t : Token) := t.1.2
def size (t : Token) := t.2.1
def chain (t : Token) := t.2.2
def first (h : Pointer) : Token := ((h,h),0,fun _ => 0)
def grow (t : Token) (s o : ℕ) : Token :=
  ((t.root,(true,s,1)),t.size+1,store t.chain t.size o)
end Token

def mark (x : Refill.File F) (j i k o : ℕ) : Selector :=
  if k = 0 ∨ headAt x o i ≠ j then (k,loc x o j) else zeroSel

structure Models (x : Refill.File F) (o j : ℕ) (t : Token) (w : Slot) : Prop where
  roots : t.1 = w.1
  size : t.size = w.depth
  clock : ∀ k < t.size, t.chain k < o ∧ peak x (t.chain k) = j ∧ touches x (t.chain k) j = true
  shared : ∀ k < t.size, headAt x o j = j → ∀ i < x.width,
    touches x (t.chain k) i = true → headAt x o i = j
  absent : ∀ i, (i < x.width → 0 < t.size → touches x (t.chain (t.size-1)) i ≠ true) →
    w.table i = zeroSel
  found : ∀ k < t.size, ∀ i < x.width, touches x (t.chain k) i = true →
    (0 < k → touches x (t.chain (k-1)) i ≠ true) →
    w.table i = mark x j i k (t.chain k)

namespace Models
variable {r₀ : Token} {w : Slot} (q : Models x o j r₀ w)

theorem first (x : Refill.File F) (o j : ℕ) (h : Pointer) :
    Models x o j (Token.first h) (Slot.single h) :=
  ⟨rfl,rfl,fun _ b => (Nat.not_lt_zero _ b).elim,fun _ b => (Nat.not_lt_zero _ b).elim,
    fun _ _ => rfl,fun _ b => (Nat.not_lt_zero _ b).elim⟩

include q

theorem head : r₀.head = w.head := congrArg Prod.snd q.roots
theorem root : r₀.root = w.root := congrArg Prod.fst q.roots

theorem extend_mem (g : Nested x) (h : o < x.count) (e : j < x.width)
    (a : touches x o j = true) (b : k < r₀.size) (u : i < x.width) :
    touches x (r₀.chain k) i = true → touches x o i = true :=
  g.up _ _ (q.clock k b).1.le h _ e (q.clock k b).2.2 a _ u

theorem keep (g : Nested x) (h : o < x.count) (e : j < x.width) :
    Models x (o+1) j r₀ w := by
  refine ⟨q.roots,q.size,fun k b => ⟨(q.clock k b).1.trans (Nat.lt_succ_self _),
    (q.clock k b).2⟩,?_,q.absent,q.found⟩
  intro k b l i u a
  by_cases y : touches x o j = true
  · exact (head_add (q.extend_mem g h e y b u a)).trans ((head_add y).symm.trans l)
  have r : touches x o i ≠ true := fun z =>
    y (g.up _ _ (q.clock k b).1.le h _ u a z _ e (q.clock k b).2.2)
  exact (head_same (Nat.le_succ _) (depth_skip r)).trans
    (q.shared k b ((head_same (Nat.le_succ _) (depth_skip y)).symm.trans l) i u a)

end Models

end NR53.Branched.Restitch.Slim
