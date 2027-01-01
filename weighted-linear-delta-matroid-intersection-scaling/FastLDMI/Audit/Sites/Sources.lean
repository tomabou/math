import FastLDMI.Audit.Sites.Setup
import FastLDMI.Arms.TJ.BuildMany.Fill

/-!
Materialize the source array and its address map in one traversal.
Only listed addresses are written. A single zero row is shared by
all other addresses in the denotation of `BuildMany.panel`.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable {C : V → V → K}

def zeros (K : Type) [Field K] : (n : ℕ) → Measured (Fin n → K)
  | 0 => ⟨Fin.elim0,0⟩
  | k+1 =>
    let t := zeros K k
    ⟨Fin.cons (α:=fun _ => K) 0 t.result,t.time + steps [.read,.jump,.write,.write]⟩

theorem zeros_exact (K : Type) [Field K] (n : ℕ) : zeros K n = ⟨0,n*4⟩ := by
  induction n with
  | zero =>
    rw [zeros]
    congr 1
    funext i;exact Fin.elim0 i
  | succ k ih =>
    rw [zeros,ih,Nat.add_mul,Nat.one_mul]
    congr 1
    funext i; cases i using Fin.cases <;> simp

def gatherRows (n : ℕ) (U : List (TF.Entry V K)) (C : V → V → K) :
    (l : List V) → Measured ((Fin l.length → V) × (V → Option (Fin n → K)))
  | [] => ⟨(Fin.elim0,fun _ => none),steps [.read,.jump,.write]⟩
  | i::l =>
    let w := fillRows n U (C i)
    let t := gatherRows n U C l
    ⟨(Fin.cons (α:=fun _ => V) i t.result.1,
        Function.update t.result.2 i (some w.result)),
      steps [.read,.read,.jump,.read,.read,.jump,.read,.read,.write,.write,
        .write,.write] + w.time + t.time⟩

theorem gather_exact (n : ℕ) (M : List (Loom.Block V K)) (C : V → V → K) (l : List V) :
    gatherRows n (Loom.flat M) C l =
      ⟨(l.get,fun i => if i ∈ l then some (TF.fill n (Loom.flat M) (C i)).result else none),
        BuildMany.fees n M C l⟩ := by
  induction l with
  | nil =>
    simp only [gatherRows,BuildMany.fees,List.not_mem_nil,if_false]
    congr 2
    funext i; exact Fin.elim0 i
  | cons i l ih =>
    rw [gatherRows,ih,fill_exact,BuildMany.fees]
    congr 2
    · funext j; cases j using Fin.cases <;> simp
    funext j
    by_cases e : j = i
    · subst j; simp
    simp [e]

end FastLDMI.Audit.Sites
