import FastLDMI.MM.Core
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.Function.Basic

/-!
Persistent sparse arrays implemented by binary tries. Each internal
node holds two references. A constant subtree of arbitrary height holds
a single value reference. Reads and writes visit one path, and a write
shares the unaffected subtrees. The height is itself computed by
halving, including the comparison at the last level.
-/

namespace FastLDMI.Blocking.Sparse
open MM

def levels (n : ℕ) := n.log2 + 1

def heightRun (n : ℕ) : Result ℕ :=
  if 2 ≤ n then
    let h := heightRun (n / 2)
    ⟨h.value+1,1+1+1+h.cost+1⟩
  else ⟨1,1+1+1⟩
termination_by n
decreasing_by omega

theorem height_exact (n : ℕ) :
    (heightRun n).value = levels n ∧ (heightRun n).cost + 1 = 4*levels n := by
  rw [heightRun]
  split
  · rename_i h
    obtain ⟨a,b⟩ := height_exact (n/2)
    simp only [levels] at *
    rw [Nat.log2_def n,if_pos h]
    omega
  rename_i h
  simp [levels,Nat.log2_def n,h]
termination_by n
decreasing_by omega

inductive Trie (A : Type) : ℕ → Type where
  | flat {h} (x : A) : Trie A h
  | fork {h} : Trie A h → Trie A h → Trie A (h+1)

namespace Trie
variable {A : Type} {h n : ℕ}

def value : Trie A 0 → A
  | .flat x => x

def kids : Trie A (h+1) → Trie A h × Trie A h
  | .flat x => (.flat x,.flat x)
  | .fork l r => (l,r)

/-- Each level performs index division, remainder, comparison and branch,
node tag and branch, retrieval of two pointers and the recursive call. -/
def get : {h : ℕ} → Trie A h → ℕ → Result A
  | 0,t,_ => ⟨t.value,1+1⟩
  | _+1,t,i =>
    let d := t.kids
    let a := get (if i%2 = 0 then d.1 else d.2) (i/2)
    ⟨a.value,1+1+1+1+1+1+1+1+1+a.cost⟩

/-- At a write each newly allocated node has a tag and two pointers. -/
def put : {h : ℕ} → Trie A h → ℕ → A → Result (Trie A h)
  | 0,_,_,v => ⟨.flat v,1+1+1⟩
  | _+1,t,i,v =>
    let d := t.kids
    if i%2 = 0 then
      let a := put d.1 (i/2) v
      ⟨.fork a.value d.2,1+1+1+1+1+1+1+1+1+a.cost+3⟩
    else
      let a := put d.2 (i/2) v
      ⟨.fork d.1 a.value,1+1+1+1+1+1+1+1+1+a.cost+3⟩

theorem get_cost (t : Trie A h) (i : ℕ) : (get t i).cost = 2+9*h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [get,ih]; omega

theorem put_cost (t : Trie A h) (i : ℕ) (v : A) : (put t i v).cost = 3+12*h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [put]; split <;> simp only [ih] <;> omega

theorem get_flat (v : A) (h i : ℕ) : (get (.flat (h := h) v) i).value = v := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp [get,kids,ih]

theorem get_put (t : Trie A h) {i j : ℕ} (v : A) (hi : i < 2^h) (hj : j < 2^h) :
    (get (put t i v).value j).value = if j = i then v else (get t j).value := by
  induction h generalizing i j with
  | zero =>
    have e : j = i := by simp only [Nat.pow_zero] at *; omega
    rw [if_pos e]
    rfl
  | succ h ih =>
    rw [Nat.pow_succ] at hi hj
    have i' : i/2 < 2^h := by omega
    have j' : j/2 < 2^h := by omega
    by_cases ei : i%2 = 0 <;> by_cases ej : j%2 = 0
    · have r : j/2 = i/2 ↔ j = i := by omega
      simp only [put,get,kids,ei,ej,if_true,ih _ i' j',r]
    · have r : j ≠ i := by omega
      simp [put,get,kids,ei,ej,r]
    · have r : j ≠ i := by omega
      simp [put,get,kids,ei,ej,r]
    · have r : j/2 = i/2 ↔ j = i := by omega
      simp only [put,get,kids,ei,ej,if_false,ih _ i' j',r]

def data (t : Trie A (levels n)) (i : Fin n) := (get t i.val).value

theorem data_flat (v : A) : data (.flat v) = fun _ : Fin n => v :=
  funext fun _ => get_flat _ _ _

theorem data_put (t : Trie A (levels n)) (i : Fin n) (v : A) :
    data (put t i.val v).value = Function.update (data t) i v := by
  funext j
  have bound (k : Fin n) : k.val < 2^(levels n) := k.isLt.trans Nat.lt_log2_self
  rw [data,get_put _ _ (bound i) (bound j),Function.update_apply]
  simp [data,Fin.ext_iff]

end Trie
end FastLDMI.Blocking.Sparse
