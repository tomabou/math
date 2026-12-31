import Rank2.Large.RightBlock

/-! Data shared by all batches during one trial time. The matrices
D and Q are already restricted to the moved rows and pivot windows.
The full inverse and right quotient in the semantic state are never
read by the program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Code Run Transfer Scheme

structure Site (m : ℕ) (I J : Type) where
  W : Finset (Line m)
  Y : Finset I
  Z : Finset J

namespace Site
variable {m a b n w H D : ℕ} {I J K : Type} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {p : Zones (Fin m)} {g : Gauge K}
  {α : Site m I J} {u : Scheme n w H D}

abbrev Frame (α : Site m I J) :=
  Both (Mat I (Line m)) (Both (Mat (Line m) (Line m))
    (Both (Mat (Line m) J) (Both (Mat α.W α.W) (Mat α.Z α.Y))))

structure Snapshot (α : Site m I J) (K : Type) where
  L : Matrix I (Line m) K
  C : Matrix (Line m) (Line m) K
  R : Matrix (Line m) J K
  S : Matrix (Line m) (Line m) K
  Q : Matrix α.Z α.Y K
  N : Matrix J J K

namespace Snapshot
variable {x : Snapshot α K}

def frame (x : Snapshot α K) : α.Frame K :=
  (x.L,x.C,x.R,sectionM x.S α.W,x.Q)

def center (x : Snapshot α K) := inner x.C x.S x.L x.R (raise α.Y α.Z x.Q)
def right (x : Snapshot α K) := x.R*x.Nᵀ

structure Ready (x : Snapshot α K) (g : Gauge K) (b n : ℕ) : Prop where
  left : Small g b x.L
  base : Small g b x.C
  rows : Small g b x.R
  moved : Small g b (sectionM x.S α.W)
  pivot : Small g b x.Q
  support : Supported α.W x.S
  quotient : Chart x.N α.Z (space x.Rᵀ α.W)
  w : Fintype.card α.W ≤ n
  y : Fintype.card α.Y ≤ n
  z : Fintype.card α.Z ≤ n

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Ready.raise {c : ℕ} (h : x.Ready g b n) (hb : b ≤ c) : x.Ready g c n :=
  ⟨h.left.mono hb,h.base.mono hb,h.rows.mono hb,h.moved.mono hb,h.pivot.mono hb,
    h.support,h.quotient,h.w,h.y,h.z⟩

end Snapshot

def left (α : Site m I J) : Code α.Frame (Mat I (Line m)) := .fst
def base (α : Site m I J) : Code α.Frame (Mat (Line m) (Line m)) := .seq .snd .fst
def rows (α : Site m I J) : Code α.Frame (Mat (Line m) J) := .seq .snd (.seq .snd .fst)
def moved (α : Site m I J) : Code α.Frame (Mat α.W α.W) :=
  .seq .snd (.seq .snd (.seq .snd .fst))
def pivot (α : Site m I J) : Code α.Frame (Mat α.Z α.Y) :=
  .seq .snd (.seq .snd (.seq .snd .snd))

variable [DecidableEq K] {E : Wire} {y : E K} {f : Code E α.Frame} {x : Snapshot α K}

structure Read (u : Scheme n w H D) (g : Gauge K) (b : ℕ) (y : E K)
    (f : Code E α.Frame) (x : Snapshot α K) : Prop where
  left : u.Done g b y (f.seq α.left) x.L 0
  base : u.Done g b y (f.seq α.base) x.C 0
  rows : u.Done g b y (f.seq α.rows) x.R 0
  moved : u.Done g b y (f.seq α.moved) (sectionM x.S α.W) 0
  pivot : u.Done g b y (f.seq α.pivot) x.Q 0

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Snapshot.Ready.read (h : x.Ready g b n) (u : Scheme n w H D)
    (hf : Meets (f.run (height g) y) x.frame 0 0) : Read u g b y f x := by
  constructor
  · exact Done.start _ (seq_meets hf ⟨rfl,le_rfl,le_rfl⟩) h.left
  · exact Done.start _ (seq_meets hf ⟨rfl,le_rfl,le_rfl⟩) h.base
  · exact Done.start _ (seq_meets hf ⟨rfl,le_rfl,le_rfl⟩) h.rows
  · exact Done.start _ (seq_meets hf ⟨rfl,le_rfl,le_rfl⟩) h.moved
  · exact Done.start _ (seq_meets hf ⟨rfl,le_rfl,le_rfl⟩) h.pivot

end Site
end Rank2.Large
