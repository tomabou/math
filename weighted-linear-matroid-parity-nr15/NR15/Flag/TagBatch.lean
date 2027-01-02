import NR15.Flag.TagGraft
import NR15.Flag.Scatter

/-! Install a consecutive group of new label records. Each record
is a copy of the numerical support with recursive child names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.TagTree
open NR53 NR15.Run NR15.Root.DNS Finset RangeCheck
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k l n m a b : ℕ}
    {ι : Type*} {T : ι → ℝ} {S Q : Finset ℕ}

open Numerical
abbrev Batch := ((ℕ × Mem Ids) × Mem ℕ) × ℕ × Array
def size (x : Batch) := x.1.1.1
def refs (x : Batch) := x.1.1.2
def ids (x : Batch) := x.1.2
def origin (x : Batch) := x.2.1
def old (x : Batch) := x.2.2
def item (x : Batch) (i : ℕ) := branch (links (refs x i) (ids x))
def build (x : Batch) := tab (leaf 0) (size x) (item x)
def add (x : Batch) := scatter (size x) (fun j => origin x+j) (build x) (old x)
variable {x : Batch}

theorem intact (x : Batch) : Agrees (old x) (add x) (origin x) := by
  intro i h
  exact scatter_off fun _ _ => (h.trans_le (Nat.le_add_right _ _)).ne

theorem placed (h : i < size x) : add x (origin x+i) = item x i := by
  rw [add,scatter_on (dest:=fun j => origin x+j) h fun _ _ e => by rw [Nat.add_left_cancel e]]
  exact tab_in _ _ h

variable {c : ι → Batch} {U : ι → ℝ}
    (u : Budget T) (v : Budget U) (r : ∀ i, (size (c i):ℝ) * U i ≤ T i)
    (w₀ : ∀ i, ∀ j < size (c i), ((refs (c i) j).1:ℝ) ≤ U i)
include u v r w₀

theorem paid_build : Paid F c (build ∘ c) T := by
  let n := size ∘ c
  refine Paid.tabulate (n:=n) (f:=fun i => item (c i)) u v 1
    (fun i => by simpa [n] using r i)
    ((show Fixed F size by circuit).paid _ u)
    ((show Fixed F (fun _ : Batch => leaf 0) by circuit).paid _ u) ?_
  let j := fun a : Tick n => (c a.1,a.2.val)
  have p : Budget (fun a : Tick n => U a.1) := fun a => v _
  have g := Fixed.var (F:=F) (X:=Batch × ℕ)
  have y := (g.fst.fst.fst.snd.get g.snd).fst
  have q := y.payTab (Fixed.num 0) (show Fixed F (fun x : (Batch × ℕ) × ℕ =>
    (ids x.1.1) ((refs x.1.1 x.1.2).2 x.2)) by circuit) j p
    (fun i => w₀ _ _ i.2.isLt)
  exact ((Fixed.bit false).paid _ p).pair ((y.paid _ p).pair q)

theorem paid_add : Paid F c (add ∘ c) T := by
  have b : ∀ i, (size (c i):ℝ) ≤ T i :=
    fun i => (le_mul_of_one_le_right (by positivity) (v i)).trans (r i)
  exact (Paid.input.pair (paid_build u v r w₀)).seq (pay_scatter
    (show Fixed F (fun a : Batch × Array => size a.1) by circuit)
    (show Fixed F (fun z : (Batch × Array) × ℕ => origin z.1.1+z.2) by circuit)
    (Fixed.var.fst.snd.get Fixed.var.snd) Fixed.var.fst.snd.snd u b)

end NR15.Flag.TagTree
