import Rank2.Internal.Book
import Rank2.Internal.Ordinal

/-! Entry reads and initialization of the pending correction table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Book

variable {m k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {g : Gauge K} {h w : ℕ} {x : A K}
    {D : Book m k K} {F : Code A (Ledger m k)}

def getLeft (F : Code A (Ledger m k)) (i : RowAddr A m) (p : Line k) : Code A Scalar :=
  .atIdx (.read (((F.seq .snd).atIdx p.1).seq .fst) i) p.2

def getRight (F : Code A (Ledger m k)) (p : Line k) (j : RowAddr A m) : Code A Scalar :=
  .read (.atIdx (((F.seq .snd).atIdx p.1).seq .snd) p.2) j

def getBase (F : Code A (Ledger m k)) : Fetch A m := Read.dense (F.seq .fst)

def read (F : Code A (Ledger m k)) : Fetch A m :=
  fun i j => .add (getBase F i j) (.sumList (fun p => .mul (getLeft F i p) (getRight F p j))
    (Merge.Formula.indices (Line k)))

def readW (k : ℕ) := 42 + (k*2*52+1+1)
def readH (k h : ℕ) := h + (k*2*(h+h+3+3)+2)+3

theorem left_ok (hF : Cost g F x D.pack 0 h) (p : Line k) {i : RowAddr A m}
    {u : Ax m} (hi : Cost g i x u 20 0) :
    Cost g (getLeft F i p) x (D.L p.1 u p.2) 25 h := by
  have hl : Cost g (((F.seq .snd).atIdx p.1).seq .fst) x (D.L p.1) 2 h :=
    (hF.right.get p.1).left
  exact ((hl.read hi).get p.2).weaken le_rfl (by simp)

theorem right_ok (hF : Cost g F x D.pack 0 h) (p : Line k) {j : RowAddr A m}
    {v : Ax m} (hj : Cost g j x v 20 0) :
    Cost g (getRight F p j) x (D.R p.1 p.2 v) 25 h := by
  have hr : Cost g (((F.seq .snd).atIdx p.1).seq .snd) x (D.R p.1) 2 h :=
    (hF.right.get p.1).right
  exact ((hr.get p.2).read hj).weaken le_rfl (by simp)

theorem read_ok (hF : Cost g F x D.pack 0 h) :
    ReadsAt g (read F) x D.flat (readW k) (readH k h) := by
  intro i j u v hi hj
  have he := Read.dense_ok hF.left i j u v hi hj
  have hs := Cost.orderedSum (f := fun p => Code.mul (getLeft F i p) (getRight F p j))
    (a := fun p : Line k => D.L p.1 u p.2 * D.R p.1 p.2 v)
    (fun p => (left_ok hF p hi).mul (right_ok hF p hj))
  rw [show Fintype.card (Line k) = k*2 by simp [Line]] at hs
  rw [flat_cell]
  exact he.add hs

def zeros (I J : Type) [Fintype I] [Fintype J] : Code A (Mat I J) :=
  .matrix fun _ _ => .lit false

def startup (k : ℕ) (p : Code A (Face m)) : Code A (Ledger m k) :=
  .pair p (.tab fun _ => .pair (zeros _ _) (zeros _ _))

def zeroW (m : ℕ) := Code.matCost (m*2+1) 2 1 + Code.matCost 2 (m*2+1) 1

theorem zeros_ok (g : Gauge K) (x : A K) (I J : Type) [Fintype I] [Fintype J] :
    Cost g (zeros I J) x (0 : Matrix I J K) (Code.matCost (Fintype.card I) (Fintype.card J) 1) 2 :=
  Cost.matrix (fun _ _ => Cost.lit g x false)

theorem startup_ok {p : Code A (Face m)} {M : Surface m K} (hp : Cost g p x M w h) (k : ℕ) :
    Cost g (startup k p) x (blank M k).pack (w + k*(zeroW m+2)) (max h 2) := by
  have hz := (zeros_ok g x (Ax m) (Fin 2)).pair (zeros_ok g x (Fin 2) (Ax m))
  rw [Read.ax_card,Fintype.card_fin,max_self] at hz
  have ht := Cost.table (p := fun _ : Fin k => Code.pair (zeros (Ax m) (Fin 2)) (zeros (Fin 2) (Ax m)))
    (v := fun _ => ((0 : Matrix (Ax m) (Fin 2) K),(0 : Matrix (Fin 2) (Ax m) K)))
    (fun _ => hz)
  rw [Fintype.card_fin] at ht
  exact hp.pair ht

end Rank2.Internal.Book
