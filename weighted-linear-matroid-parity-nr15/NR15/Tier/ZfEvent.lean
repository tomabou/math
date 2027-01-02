import NR15.Tier.YaSplit
import NR53.RepairRestore
import NR53.Loops
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair Matrix Finset NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k j l b r : ℕ} [NeZero n]
  {i s : Fin n} {v : F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ}


abbrev Entry (F : Type) := (ℕ × ℕ) × F
abbrev Book (F : Type) := ℕ × Mem (Entry F)

def empty (F : Type) [Field F] : Book F := (0, fun _ => ((0,0),0))

def push (s i : ℕ) (v : F) (z : Book F) : Book F :=
  if v = 0 then z else (z.1+1,store z.2 z.1 ((s,i),v))

def index (n : ℕ) [NeZero n] (i : ℕ) : Fin n := if h : i < n then ⟨i,h⟩ else 0

def matrix (n : ℕ) [NeZero n] (e : Entry F) :=
  changeAt (index n e.1.1) (Pi.single (index n e.1.2) e.2)

def product (n : ℕ) [NeZero n] (z : Book F) :=
  chain (fun k => matrix n (z.2 k)) (fun _ => True) z.1

structure Valid (n : ℕ) (z : Book F) : Prop where
  range : ∀ k < z.1, (z.2 k).1.1 < n ∧ (z.2 k).1.2 < n ∧ (z.2 k).1.1 ≠ (z.2 k).1.2

variable {z : Book F}

theorem chain_agree {p q : Mem (Entry F)} (h : ∀ j < k, p j = q j) :
    chain (fun j => matrix n (p j)) (fun _ => True) k =
      chain (fun j => matrix n (q j)) (fun _ => True) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chain,chain,ih (fun j d => h j (Nat.lt_succ_of_lt d)),h _ (Nat.lt_succ_self _)]

theorem index_val (i : Fin n) : index n i.val = i := by simp [index,i.isLt]

theorem push_product :
    product n (push s.val i.val v z) = product n z * changeAt s (Pi.single i v) := by
  by_cases h : v = 0
  · simp [push,h]
  rw [push,ite_eq_right h,product]
  dsimp only
  rw [taken (A:=fun _ => True) trivial,store_same,chain_agree (q:=z.2)
    (fun j d => store_other _ _ (Nat.ne_of_lt d))]
  simp [product,matrix,index_val]

theorem Valid.push (p : Valid n z) (g : i = s → v = 0) :
    Valid n (Log.push s.val i.val v z) := by
  by_cases h : v = 0
  · rwa [Log.push,ite_eq_left h]
  rw [Log.push,ite_eq_right h]
  constructor
  intro j y
  change j < z.1+1 at y
  dsimp only
  by_cases e : j = z.1
  · rw [e,store_same]
    exact ⟨s.isLt,i.isLt,fun a => h (g (Fin.ext a.symm))⟩
  rw [store_other _ _ e]
  exact p.range _ (by omega)

end NR15.Log
