import NR15.Tier.ToVector
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000
open Vault
variable {S : Table F}
set_option maxRecDepth 4000
open Finset Matrix NR53.Skew NR53.Phys.Uncut NR53.Repair
variable {N J : Matrix (Fin n) (Fin n) F} {h l r : Fin n}
  {w : Work F} {x : Fin n → F} {q : Mem F} {A : Grid F} {color : Fin n → Bool}
  {X : Type} {b : X → Work F} {c : X → ℕ}
  {y : X → Mem F}

def newCol (w : Work F) (A : Grid F) (j i : ℕ) :=
  spot w j (fun k => A i (k+1))

def cell (w : Work F) (A : Grid F) (i j : ℕ) :=
  if i = 0 then newCol w A (j-1) 0
  else spot w (i-1) (fun k => newCol w A (j-1) (k+1))

def updateGrid (w : Work F) (A : Grid F) :=
  rectangle (Vault.rows (bookLib w)+1) (total w + 1) (cell w A)

theorem Transform.entry (v : Transform n N w)
    (d : Depicts m J x A) (j : Fin n) (i : Fin n) (e : i.val < m) :
    newCol w A j.val (i.val+1) = (J * Nᵀ) i j := by
  rw [newCol,collect_eq v]
  change N j ⬝ᵥ (fun k : Fin n => A (i.val + 1) (k.val + 1)) = J i ⬝ᵥ N j
  rw [dotProduct_comm,show (fun k : Fin n => A (i.val + 1) (k.val + 1)) = J i from
    funext (fun k => d.value i k e)]

theorem Transform.grid (v : Transform n N w)
    (d : Depicts (Vault.rows (bookLib w)) J x A)
    (l : total w = n)
    (p : ∀ i : Fin n, i.val < Vault.rows (bookLib w) →
      ∀ j, N i j ≠ 0 → j.val < Vault.rows (bookLib w)) :
    Depicts (Vault.rows (bookLib w)) (transport N J) (N *ᵥ x) (updateGrid w A) := by
  constructor
  · intro i
    rw [updateGrid,rectangle_in _ (Nat.succ_pos _)
      (Nat.succ_lt_succ (i.isLt.trans_eq l.symm)),cell,ite_eq_left rfl,Nat.succ_sub_one,
      newCol,collect_eq v]
    rw [show (fun k : Fin n => A 0 (k.val+1)) = x from funext d.source]
  intro i j e
  rw [updateGrid,rectangle_in _ (Nat.succ_lt_succ e)
    (Nat.succ_lt_succ (j.isLt.trans_eq l.symm)),cell,ite_eq_right (Nat.succ_ne_zero _),
    Nat.succ_sub_one,Nat.succ_sub_one,collect_eq v,transport,Matrix.mul_assoc]
  change (∑ k : Fin n, N i k * newCol w A j.val (k.val+1)) =
    ∑ k : Fin n, N i k * (J*Nᵀ) k j
  apply Finset.sum_congr rfl
  intro k _
  by_cases a : N i k = 0
  · rw [a,zero_mul,zero_mul]
  rw [v.entry d j k (p i e k a)]

def samples (w : Work F) :=
  rectangle w.1.1.2.2.1 (total w) (fun i j => spot w j (w.1.1.2.2.2 i))

theorem Transform.sample (v : Transform n N w) (l : total w = n)
    (u : i < w.1.1.2.2.1) (p : Small.Screen.Copied (w.1.1.2.2.2 i) x) :
    Small.Screen.Copied (samples w i) (N *ᵥ x) := by
  intro j
  rw [samples,rectangle_in _ u (j.isLt.trans_eq l.symm),collect_eq v]
  rw [show (fun k : Fin n => w.1.1.2.2.2 i k.val) = x from funext p]

end NR15.Chamber.Desk

