import NR15.Tier.HbJoin
import NR15.Tier.HcSync
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Phys Front NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {ι : Type*} {T : ι → ℝ}


abbrev Pair (F : Type) := Log.Book F × Log.Book F
abbrev Ledger (F : Type) := Log.Pair F × Log.Pair F

def blank (F : Type) [Field F] : Log.Pair F := (Log.empty F,Log.empty F)

def pairUp (f : Mem ℕ) (z g : Log.Pair F) : Log.Pair F :=
  (Log.join f z.1 g.1,Log.join f z.2 g.2)

def ledger (f : Mem ℕ) (z g : Ledger F) : Ledger F :=
  (pairUp f z.1 g.1,pairUp f z.2 g.2)

structure Traces (d : ℕ) (A : Matrix (Fin n) (Fin n) F) (g : Log.Pair F) : Prop where
  width : Valid n g.1
  equal : product n g.1 = A
  rows : Valid n g.2
  partialEq : Lifted d A (product n g.2)

variable {y y' : Log.Pair F}
theorem Traces.trivial : Traces d (1 : Matrix (Fin n) (Fin n) F) (blank F) := by
  have h : Valid n (Log.empty F) := ⟨fun i g => (Nat.not_lt_zero i g).elim⟩
  exact ⟨h,rfl,h,Lifted.skip⟩

theorem Traces.append (p : Traces d A y) (q : Traces a X y')
    (h : ∀ i, f i.val = (e i).val) (s : ∀ i, (e i).val < d ↔ i.val < a) :
    Traces d (A * inflate e X) (pairUp f y y') := by
  obtain ⟨c,b⟩ := joined p.width q.width h
  obtain ⟨v,t⟩ := joined p.rows q.rows h
  rw [p.equal,q.equal] at b
  refine ⟨c,b,v,?_⟩
  change Lifted d _ (product n (Log.join f y.2 y'.2))
  rw [t]
  exact p.partialEq.mul (q.partialEq.inflate s)

theorem join_blank (y : Log.Book F) (f : Mem ℕ) : Log.join f y (Log.empty F) = y := rfl
theorem pair_blank (y : Log.Pair F) (f : Mem ℕ) : pairUp f y (blank F) = y := rfl

end NR15.Log
