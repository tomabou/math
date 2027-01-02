import NR15.Flag.Auxiliary
import NR15.Flag.FrameWage
import NR53.LevelExtent

/-! A physical lifetime is indexed by the pivot and the visible
depth of an occurrence. All masses are in units of 1/(2N). -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Bands NR53.Packing NR53.Front Finset
open NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m R N h : ℕ}
    {x y : Cabinet F} {i j : Fin n} {g : ℕ}

abbrev Node (n : ℕ) := Fin n × ℕ
def region (x : Cabinet F) (a : Node n) := (Level.cell x a.2 a.1).toFinset
def nodes (n : ℕ) (x : Cabinet F) :=
  (univ.biUnion (fun i : Fin n =>
    (range (Level.depth x i.val)).image (fun g => (i,g)))).filter
      fun a => IndexStack.wide a.1 (Level.cell x a.2 a.1)
def black (x : Cabinet F) (a : Node n) :=
  (region x a).filter fun i => i.val < Level.count x
def scaled (N R : ℕ) (x : Cabinet F) (a : Node n) :=
  N * #(black x a) + 2*R * #(region x a)
def tall (N R h H : ℕ) (n : ℕ) (x : Cabinet F) :=
  ∀ j : Fin n, #((nodes n x).filter fun a =>
      j ∈ region x a ∧ 2*N*(h+1) < scaled N R x a) ≤ H

/-! For each old coordinate, the numerical log stores its new
physical address and the first old depth that survives. The flag
for a node is queried only at its own pivot. -/
abbrev Log := Mem ℕ × Mem ℕ
def keeps (u : Log) (a : Node n) := u.2 a.1.val ≤ a.2
def depthAt (x y : Cabinet F) (u : Log) (a : Node n) :=
  Level.extent y (u.1 a.1.val) - (Level.extent x a.1.val - a.2)
/-- Only the head of a physical directory interval can be charged.
An interval may represent arbitrarily many white extensions. -/
def listed (x : Cabinet F) (a : Node n) :=
  ∃ q : Fin (Level.directory x).1, ((Level.directory x).2 q.val).2.1 = a.2 ∧
    ((Level.directory x).2 q.val).2.2.2 = a.1.val
def losses (N R : ℕ) (x : Cabinet F) (u : Log) (hit : Set (Fin n)) :=
  ∑ a ∈ (nodes n x).filter (fun a => ¬keeps u a ∧ listed x a ∧ Disjoint (region x a : Set (Fin n)) hit),
    scaled N R x a

theorem mem_nodes {a : Node n} :
    a ∈ nodes n x ↔ a.2 < Level.depth x a.1.val ∧
      IndexStack.wide a.1 (Level.cell x a.2 a.1) := by
  rcases a with ⟨i,g⟩
  simp [nodes]

end NR15.Flag.Aux
