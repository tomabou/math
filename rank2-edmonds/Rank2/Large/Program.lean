import Rank2.Large.Measure
import Rank2.Large.Position
import Rank2.Large.Guide

/-! Contracts for one whole trial at one scale. The only immutable
input matrices are L, C and R. All processing of the reduced support
uses a fixed labelling arising from the preceding colouring. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

structure Program (d m s q c : ℕ) (I J C U B : Type)
    [Fintype I] [Fintype J] [Fintype C] where
  kernels : LevelKernels d m (Fintype.card C) s (AddrSet (Line m) I)
  k : ℕ
  l : ℕ
  steps : ℕ
  gap : ℕ
  keys : Keys (Fin m) U l
  chunks : I ↪ Fin c × U
  batches : Batches m B k
  W : ℕ
  F : ℕ
  G : ℕ
  full : Scheme kernels.N W F G
  n : ℕ
  w : ℕ
  H : ℕ
  H' : ℕ
  block : Scheme n w H H'
  z : ℕ
  diagram : ℕ[X]
  aligner : Contact.Aligner d z w diagram
  leftMM : MM.Product I (Line m) (Fin s)
  rightMM : MM.Product J (Line m) (Fin s)

structure Label (m : ℕ) (C : Type) where
  S : Finset (Fin m)
  tags : Marking (Fin m) (Line m) C
  pieces : C → Finset (Line m)

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype U]
  [Field K] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

def Label.Valid (M : Label m C) (L : Matrix I (Line m) K) :=
  (∀ i, (cols L).Good (M.pieces i)) ∧
  (∀ i ∈ M.S, M.tags.tag i ∈ M.pieces (M.tags.colour i)) ∧
  (∀ i ∈ M.S, (M.tags.tag i).1 = i)

namespace Program
variable (P)

def batchSize (_ : Program d m s q c I J C U B) := q*Fintype.card C
def maximum := P.steps*P.batchSize*2
def lost := Fintype.card C*2*(P.maximum*P.l)*Fintype.card C
def rate := P.gap + 5*P.maximum + c*P.maximum + P.lost*2
def bucket (b : ℕ) := roof P.kernels.N P.F P.G b 5
def low (b : ℕ) := Residual.scalarH P.kernels.N (P.bucket b) + 2
def level (b : ℕ) := b + Scheme.freshBound P.kernels.n (P.low b)
def currentBound (b : ℕ) := roof P.n P.H P.H' b 13
def viewBound (b : ℕ) := P.currentBound b + P.low b + chartBound (m*2) (P.level b)

omit [Fintype U] in
theorem lower_bucket (b : ℕ) : b ≤ P.bucket b :=
  roof_mono P.kernels.N P.F P.G b (show 0 ≤ 5 by decide)

omit [Fintype U] in
theorem lower_level (b : ℕ) : b ≤ P.level b :=
  Nat.le_add_right _ _

omit [Fintype U] in
theorem lower_view (b : ℕ) : P.low b ≤ P.viewBound b :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

omit [Fintype U] in
theorem lower_current (b : ℕ) : P.currentBound b ≤ P.viewBound b :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

structure Fits (P : Program d m s q c I J C U B) : Prop where
  rows : Fintype.card I ≤ P.kernels.N
  cols : Fintype.card J ≤ P.kernels.N
  labels : Fintype.card (Line m) ≤ P.kernels.N
  units : Fintype.card U ≤ P.kernels.N
  data : Fintype.card (AddrSet (Line m) I) ≤ P.kernels.N
  pos : 0 < s
  chunk : s ≤ P.kernels.N
  colour : 0 < Fintype.card C
  many : 0 < c
  deep : 0 < q
  total : m*2 ≤ q*P.gap
  room : P.k*Fintype.card C*2 + P.maximum +
    (P.maximum + P.k*Fintype.card C*2) ≤ P.n
  width : P.n+P.n ≤ P.kernels.wide
  group : Fintype.card C*2 ≤ P.n
  price : Deck.price P.n (Fintype.card C*2) 4 ≤ P.w
  merge : P.batchSize*2 ≤ P.z
  contact : P.z ≤ P.n
  left : MM.Valid P.leftMM P.kernels.t P.kernels.c
  right : MM.Valid P.rightMM P.kernels.t P.kernels.c
  product : MM.Valid P.kernels.product P.kernels.t P.kernels.c
  sentinel : ∀ i, P.kernels.unit i = .inr (.inr i)
  reach : Reach.Structure

variable {P}

theorem Fits.width_bound (h : P.Fits) : P.maximum ≤ P.n :=
  (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans h.room)

theorem Fits.contact_bound (h : P.Fits) : P.z ≤ P.kernels.N :=
  h.contact.trans ((Nat.le_add_right _ _).trans (h.width.trans P.kernels.outer))

end Program

structure Ready (P : Program d m s q c I J C U B) (M : Label m C) (g : Gauge K)
    (b : ℕ) (z : Fin d → K) (D : Instance m I J K) : Prop where
  fits : P.Fits
  valid : M.Valid D.L
  small : D.Small g b
  alphabet : Stage.Alphabet g b z
  two : 2 ≤ b

structure Equipped [DecidableEq U] (P : Program d m s q c I J C U B) (M : Label m C) (g : Gauge K)
    (b : ℕ) (z : Fin d → K) (D : Instance m I J K) (A : C × Bool → Matrix U (Line m) K) : Prop
    extends Ready P M g b z D where
  indexed : Indexed P.keys M.tags M.S D.L A
  buckets : ∀ i, Small g (P.bucket b) (A i)

namespace Ready
theorem left (h : Ready P M g b z D) :
    Residual.Limits P.leftMM g D.L P.kernels.N b P.kernels.t P.kernels.c :=
  ⟨h.fits.left,h.small.1,h.fits.rows,h.fits.labels,h.fits.pos,h.fits.chunk⟩

theorem right (h : Ready P M g b z D) :
    Residual.Limits P.rightMM g D.Rᵀ P.kernels.N b P.kernels.t P.kernels.c :=
  ⟨h.fits.right,h.small.2.2.transpose,h.fits.cols,h.fits.labels,h.fits.pos,h.fits.chunk⟩

theorem kernel (h : Ready P M g b z D) :
    P.kernels.Ready g b (P.level b) z (raw D.C D.L) := by
  have ht := h.two.trans (P.lower_level b)
  refine ⟨h.alphabet,⟨h.fits.product,?_,h.fits.labels,h.fits.data,h.fits.pos,h.fits.chunk⟩,
    fun i => by rw [h.fits.sentinel i]; rfl,ht⟩
  rintro i (j | j | j)
  · exact (h.small.2.1 j i).trans (P.lower_level b)
  · exact (h.small.1 j i).trans (P.lower_level b)
  · change height g ((1 : Matrix (Line m) (Line m) K) i j) ≤ P.level b
    rw [Matrix.one_apply]
    split
    · exact (height_one g).trans ht
    · exact (height_zero g).trans ht

end Ready
end Rank2.Large.Trial
