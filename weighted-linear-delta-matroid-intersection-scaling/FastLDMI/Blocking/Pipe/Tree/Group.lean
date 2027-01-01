import FastLDMI.Blocking.Pipe.Tree.ReopeningTime
import FastLDMI.Arms.TF.Identical

/-! Each transiting site owns a circuit and a contiguous interval of labels. Only the circuit and two handles are used at runtime. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

abbrev Zone (N : ℕ) (K : Type) := Arms.Site (Fin N) K
abbrev Bundle (N : ℕ) (K : Type) := Arms.TF.Band (Fin N) (Fin N) K
abbrev Color (N : ℕ) (K : Type) := Fin N → Fin N → K
abbrev Choices (N : ℕ) := Fin N → Finset (Fin N)

structure Group (N : ℕ) (K : Type) where
  site : Zone N K
  circuit : Arms.TF.Engine (Fin N) K
  base : ℕ

namespace Group
variable {X Y : Group N K}

def size (X : Group N K) := X.circuit.width+1
def stamp (X : Group N K) := X.base+1
def bound (X : Group N K) := X.base+X.size

def within (X : Group N K) (i : Fin N) := X.base ≤ i.val ∧ i.val < X.bound

def index (X : Group N K) (i : ℕ) : Fin N :=
  if h : i < N then ⟨i,h⟩ else X.site.pivot

def cap (X : Group N K) := X.index X.base

def pos (X : Group N K) (i : Fin X.circuit.width) :=
  X.index (X.stamp + (Fin.rev i).val)

def address (X : Group N K) (i : Fin X.circuit.width) :=
  X.index (X.stamp + i.val)

def band (X : Group N K) : Bundle N K := ⟨X.site,univ.image X.pos,X.cap⟩

theorem positive (X : Group N K) : X.base < X.bound := by
  unfold bound size;omega

theorem stamp_le (X : Group N K) : X.stamp ≤ X.bound := X.positive

theorem index_val (X : Group N K) {a : ℕ} (e : a < N) : (X.index a).val = a := by
  rw [index,dif_pos e]

theorem cap_val (e : X.bound ≤ N) : X.cap.val = X.base :=
  X.index_val (X.positive.trans_le e)

theorem pos_val (e : X.bound ≤ N) (i : Fin X.circuit.width) :
    (X.pos i).val = X.stamp + (Fin.rev i).val :=
  X.index_val (by unfold stamp;unfold bound size at e;have := (Fin.rev i).isLt;omega)

theorem address_val (e : X.bound ≤ N) (i : Fin X.circuit.width) :
    (X.address i).val = X.stamp + i.val :=
  X.index_val (by unfold stamp;unfold bound size at e;omega)

end Group

end
end FastLDMI.Blocking.Tree
