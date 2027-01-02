import NR15.Root.HiChain
import NR15.Root.HiSearch
import NR53.Front

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Lines
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}

abbrev Core (F : Type) := Front.Data F × Mem ℤ × Mem ℕ
abbrev Wire (F : Type) := Core F × Chain.Links

def prepare (x : Core F) : Wire F := (x,Chain.build x.1.2.1 x.1.1.1)
def count (x : Core F) (i : ℕ) := min x.1.1.1 (Front.width x.1 i)

def target (x : Wire F) (i k : ℕ) :=
  if k < 3 then
    let b := if k = 1 then x.2.1 (x.1.1.2.1 i) else x.2.2 i
    if k = 0 then x.1.1.2.1 i else if b = 0 then i else b-1
  else if Front.edge x.1.1 i (k-3) = 0 then i else k - 3

def fee (x : Wire F) (i k : ℕ) :=
  if k < 3 then 0 else (x.1.2.1 i + x.1.2.1 (k-3)).toNat

def graph (F : Type) [Field F] [DecidableEq F] : Search.Graph (Wire F) where
  n x := x.1.1.1.1
  seed x := x.1.2.2
  deg x i := 3 + count x.1 i
  dst := target
  fee := fee

theorem fast : (graph F).Fast F := by
  constructor <;> simp only [graph] <;> circuit

variable {x : Core F} {s : Search.Labels} {i j k : ℕ}

def Proper (x : Core F) := ∀ j < x.1.1.1, x.1.2.1 j < x.1.1.1 ∧ x.1.2.1 (x.1.2.1 j) = x.1.2.1 j

theorem small (lt : k < 3) :
    target (prepare x) i k = Chain.get x.1.2.1 x.1.1.1 i k := by
  simp [target,prepare,Chain.get,lt];rfl

theorem ok (v : Proper x) : (graph F).OK (prepare x) := by
  intro i hi k hk
  change target (prepare x) i k < x.1.1.1
  change k < 3 + min x.1.1.1 (Front.width x.1 i) at hk
  change i < x.1.1.1 at hi
  by_cases e : k < 3
  · rw [small e];exact (Chain.same hi v k).1
  simp only [target,ite_eq_right e]
  split <;> omega

theorem linked (a : Search.Optimal (graph F) (prepare x) s) :
    Chain.Linked x.1.2.1 (fun i => (s i).1) x.1.1.1 := by
  intro i hi k hk
  have q := a.upper i hi k (show k < 3 + count x i by omega)
  change (s i).1 ≤ (s (target (prepare x) i k)).1 + fee (prepare x) i k at q
  simpa only [fee,ite_eq_left hk,Nat.add_zero,small hk] using q

theorem limit (a : Search.Optimal (graph F) (prepare x) s)
    (hi : i < x.1.1.1) (hj : j < x.1.1.1) (w : Front.edge x.1 i j ≠ 0) :
    (s i).1 ≤ (s j).1 + (x.2.1 i + x.2.1 j).toNat := by
  have z : j < Front.width x.1 i := by
    unfold Front.width
    unfold Front.edge at w
    split_ifs at * <;> first |omega|exact absurd rfl w
  have e : j < count x i := lt_min hj z
  have q := a.upper i hi (j+3) (show j+3 < 3 + count x i by omega)
  change (s i).1 ≤ (s (target (prepare x) i (j+3))).1 + fee (prepare x) i (j+3) at q
  simpa [fee,target,prepare,w] using q

theorem budget (x : Core F) :
    Search.work (graph F) (prepare x) ≤ (2 + x.1.1.1 * (6 + 2*x.1.1.2))*logFactor (2*x.1.1.1) := by
  apply Nat.mul_le_mul_right
  let n := x.1.1.1
  let m := x.1.1.2
  have h : ∑ i ∈ range n, ((graph F).deg (prepare x) i + 1) ≤
      ∑ i ∈ range n, ((4 + m) + if i < m then n else 0) := by
    apply sum_le_sum
    intro i hi
    change 3 + min n (if i < m then n else m) + 1 ≤ _
    split <;> omega
  have u : ((range n).filter (fun i => i < m)).card ≤ m :=
    card_le_card (show ((range n).filter (fun i => i < m)) ⊆ range m from
      fun i hi => mem_range.mpr (mem_filter.mp hi).2) |>.trans (card_range _).le
  rw [sum_add_distrib (f:=fun _ => 4+m),←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_range] at h
  change 2*n+2+(∑ i ∈ range n, ((graph F).deg (prepare x) i + 1)) ≤ 2+n*(6+2*m)
  nlinarith [Nat.mul_le_mul_right n u]

end Lines
end NR15.Root.High
