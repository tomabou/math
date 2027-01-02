import NR15.Flag.MergeRun
import NR53.BisectCost

/-! Persistent snapshots of one contact row. An entry with last visible
slot q is erased just before slot q+1. All snapshots of the row together
take quasilinear time in the sum of its length and the slot count. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

def hit (n : ℕ) (q : Mem ℤ) (x : Mem ℕ) (t i : ℕ) :=
  if decide (i < n) then decide ((t:ℤ) ≤ q (x i)) else true

def cut (n : ℕ) (q : Mem ℤ) (x : Mem ℕ) (t : ℕ) :=
  Bisect.boundary (hit n q x t) n

theorem cut_le (n : ℕ) (q : Mem ℤ) (x : Mem ℕ) (t : ℕ) :
    cut n q x t ≤ n := (Bisect.spec (show hit n q x t n = true by simp [hit])).1

theorem cut_mem (h : Merge.Up q x 0 n) (e : i < n) :
    cut n q x t ≤ i ↔ (t:ℤ) ≤ q (x i) := by
  let c := cut n q x t
  obtain ⟨a,b,u⟩ : c ≤ n ∧ hit n q x t c = true ∧
      (0 < c → hit n q x t (c-1) = false) :=
    Bisect.spec (show hit n q x t n = true by simp [hit])
  constructor
  · intro g
    have s : c < n := g.trans_lt e
    simp [hit,s] at b
    exact b.trans (h _ _ (Nat.zero_le _) g e)
  intro p
  by_contra f
  have s : i < c := lt_of_not_ge f
  specialize u (by omega)
  have v : (t:ℤ) ≤ q (x (c-1)) :=
    p.trans (h _ _ (Nat.zero_le _) (by omega) (by omega))
  simp [hit,v] at u

abbrev Rows (F : Type) := Mem (Mem F)
def wipe (x : Mem ℕ) (k : ℕ) (z : Rows F) :=
  store z (k+1) (store (z k) (x k) 0)

def film (y : Mem F) (x : Mem ℕ) := scan (fun _ => y) (wipe x)

theorem earlier (p : t ≤ m) (v : m ≤ n) :
    film y x n t = film y x m t := by
  induction n, v using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    change wipe x n (film y x n) t = _
    rw [wipe,store_other _ _ (show t ≠ n+1 by omega),ih]

theorem read (a : Merge.Perm n x) (b : k ≤ n) (e : i < n) :
    film y x n k (x i) = if k ≤ i then y (x i) else 0 := by
  rw [earlier le_rfl b]
  induction k with
  | zero => rw [ite_eq_left (Nat.zero_le i)]; rfl
  | succ k ih =>
    change wipe x k (film y x k) (k+1) _ = _
    rw [wipe,store_same]
    by_cases p : i = k
    · subst i; rw [store_same,ite_eq_right (by omega)]
    have g : x i ≠ x k := fun h => p (a.inj (mem_range.mpr e)
      (mem_range.mpr (by omega)) h)
    rw [store_other _ _ g,ih (by omega)]
    simp only [show k+1 ≤ i ↔ k ≤ i by omega]

def expose (n m : ℕ) (y : Mem F) (q : Mem ℤ) :=
  let x := Merge.sort q n
  let z := film y x n
  tab y (m+1) fun t => z (cut n q x t)

theorem expose_read (v : t ≤ m) (e : j < n) :
    expose n m y q t j = if (t:ℤ) ≤ q j then y j else 0 := by
  obtain ⟨i,f,rfl⟩ := (Merge.perm q n).covers j e
  rw [expose,tab_in _ _ (Nat.lt_succ_of_le v),read (Merge.perm q n) (cut_le ..) f]
  simp only [cut_mem (Merge.up q n) f]

end NR15.Flag.Glass
