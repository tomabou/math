import UComplete
import UMap

/-!
# A flat input array and a materialized certificate

The first sheet contains the constant matrix. The remaining sheets
contain the successive variable coefficients. For a supplied grid,
its cells follow the sheets. Matrix storage is row major. All field
access is through the interpreter. Each certificate index and label
is written individually.
-/
set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform
open Edmonds
variable {I J F α : Type} {m n p : ℕ}

instance Ix.optionFin : Ix (Option (Fin m)) := ⟨m+1,(finSuccEquiv m).symm⟩

def address [Ix I] (i : I) : Slot := .cell (Ix.equiv i).val

namespace Tape

def init [Ix I] (v : I → F) : Tape F :=
  ⟨Array.ofFn (fun i => v (Ix.equiv.symm i))⟩

variable [Ix I] (v : I → F)

theorem init_size : (init v).data.size = Ix.size I := Array.size_ofFn

theorem init_valid (i : I) : (init v).valid (address i) := by
  change (Ix.equiv i).val < (init v).data.size
  rw [init_size]
  exact (Ix.equiv i).isLt

theorem init_all {P : F → Prop} (h : ∀ i, P (v i)) (j : Fin (init v).data.size) :
    P (init v).data[j.val] := by
  unfold init
  rw [Array.getElem_ofFn]
  exact h _

variable [Field F]

theorem init_read (i : I) : (init v).read (address i) = v i := by
  simp [init,read,address]

variable [Height F]

theorem init_vec {b : ℕ} (h : ∀ i, ht (v i) ≤ b) :
    (init v).Vec address v b :=
  fun i => ⟨init_valid v i,init_read v i,h i⟩

end Tape

def nCells (m n p : ℕ) := (m+1) * (n*p)

theorem nCells_eq : Ix.size (Cells m n p) = nCells m n p := rfl

theorem nCells_le (m n p : ℕ) : nCells m n p ≤ (size m n p+1)^3 := by
  unfold nCells size
  ring_nf
  omega

def Job.copyArray [Ix I] (a : I → α) : Job (I → α) := tab (fun i => pure (a i))

namespace Job

def writeAnswer (a : Answer m n p) : Job (Answer m n p) := do
  let _ ← visit
  let rows ← copyArray a.rows
  let cols ← copyArray a.cols
  let labels ← copyArray a.labels
  return ⟨a.rank,rows,cols,labels⟩

def solve (D : Cells m n p → Slot) (G : Fin (gridSize m) → Slot) : Job (Answer m n p) := do
  let a ← complete (Matrix.of (fun i j => D (none,i,j)))
    (fun k => Matrix.of (fun i j => D (some k,i,j))) G
  writeAnswer a

end Job

def outFee (m p : ℕ) := 4 + (p*12+2 + (p*12+2 + (m*12+2)))
def solveFee (m n p : ℕ) := workFee m n p + outFee m p

namespace Checks
variable [Field F] [Height F] [DecidableEq F] {s : Tape F}
    {b L : ℕ} {D : Cells m n p → Slot}
    {u : Input m n p F} {G : Fin (gridSize m) → Slot} {g : Fin (gridSize m) → F}

theorem copyArray [Fintype I] [Ix I] (s : Tape F) (a : I → α) (H : ℕ) :
    Checks s (Job.copyArray a) (card I * 12+2) H (fun _ w => w = a) := by
  unfold Job.copyArray
  refine (tab (c := 0) (P := fun i _ x => x = a i)
    (fun _ _ _ _ _ h => h) (fun _ _ _ => .done rfl)).map ?_
  exact fun _ _ _ out => funext out

theorem writeAnswer (s : Tape F) (a : Answer m n p) (h : a.rank ≤ p) (H : ℕ) :
    Checks s (Job.writeAnswer a) (outFee m p) H (fun _ x => x = a) := by
  unfold Job.writeAnswer
  refine (visit s H).bind' (d := p*12+2+(p*12+2+(m*12+2))) le_rfl le_rfl ?_
  intro t _ _ _
  refine (copyArray t a.rows H).bind' (d := p*12+2+(m*12+2)) (by rw [card_fin]; omega) le_rfl ?_
  rintro u _ _ rfl
  refine (copyArray u a.cols H).bind' (d := m*12+2) (by rw [card_fin]; omega) le_rfl ?_
  rintro w _ _ rfl
  refine (copyArray w a.labels H).bind' (d := 0) (by rw [card_fin]) le_rfl ?_
  rintro _ _ _ rfl
  exact .done rfl

theorem solve [Infinite F] (hd : s.Vec D u.data b) (r : u.rankTwo)
    (hg : s.Vec G g L) (ig : Function.Injective g) :
    Checks s (Job.solve D G) (solveFee m n p) (workHeight (size m n p) b L)
      (fun _ c => c.Valid u.A u.B (firstThree g)) := by
  unfold Job.solve
  refine (complete (u := u) (b := b)
    (A := Matrix.of (fun i j => D (none,i,j)))
    (B := fun k => Matrix.of (fun i j => D (some k,i,j)))
    (fun i j => hd (none,i,j)) (fun k i j => hd (some k,i,j)) r hg ig).bind'
      (d := outFee m p) le_rfl le_rfl ?_
  intro t _ a ok
  refine (writeAnswer t a (rank_le (u := u) ok) _).map ?_
  rintro _ _ _ rfl
  exact ok

end Checks
end SymbolicRank.Uniform
