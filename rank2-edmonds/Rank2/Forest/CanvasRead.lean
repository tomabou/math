import Rank2.Forest.CanvasBound
import Rank2.Forest.Frontier
import Rank2.Meso.Read

/-! Direct access to a collection of stored strips supplies every
auxiliary entry requested by the third table. The raw cells occupy
a single packed array indexed by the component and both coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Canvas
open Internal Space Matrix Meso.Cache Code Run
open scoped Classical

variable {m p h : ℕ} {I K : Type} [Fintype I] [Field K] [DecidableEq K]
    {A A' D : Wire} {Y : Memory m p} {e : I → Line m}
    {l : Stands D Y e} {g : Gauge K} {x : A K} {C : Mid m K}

abbrev Cells (l : Stands D Y e) := Σ i : Y.nodes, ↥(region l (some i))
abbrev ArrayW (l : Stands D Y e) := Table (Cells l) Scalar
abbrev Display (A : Wire) (Y : Memory m p) :=
  Option Y.nodes → Bank A (Line m) (Line m)

def packed (l : Stands D Y e) (C : Mid m K) : ArrayW l K :=
  fun a => C a.2.val.1 a.2.val.2

def openCells (l : Stands D Y e) (p : Code A (ArrayW l)) : Display A Y
  | none => fun _ _ => .lit false
  | some j => fun i t =>
    if ht : (i,t) ∈ region l (some j) then .atIdx p ⟨j,⟨(i,t),ht⟩⟩ else .lit false

def Shows (g : Gauge K) (b : Display A Y) (x : A K) (l : Stands D Y e) (C : Mid m K)
    (h : ℕ) :=
  ∀ j, ∀ i ∈ region l j, Gives g (b j i.1 i.2) x (C i.1 i.2) 4 h

variable {b : Display A Y} {W : EntryTable m p K} {v : Probe p K}
    {y : Code A (Forecast.Rows m)}

theorem opened {p : Code A (ArrayW l)}
    (hp : Meets (p.run (height g) x) (packed l C) 0 0) (hc : Small g h C) :
    Shows g (openCells l p) x l C h := by
  rintro (_|j) ⟨i,t⟩ ht
  · simp at ht
  simp only [openCells,dite_eq_left ht]
  exact ⟨(atIdx_meets _ hp).weaken (by decide) (Nat.zero_le _),hc _ _⟩

theorem Shows.pull (hb : Shows g b x l C h) {p : Code A' A} {a : A' K}
    (hp : Meets (p.run (height g) a) x 0 0) :
    Shows g (fun i => Bank.pull p (b i)) a l C h :=
  fun i j hj => (Gives.seq hp (hb i j hj)).weaken (by decide) (max_eq_right (Nat.zero_le _)).le

theorem Shows.mono (hb : Shows g b x l C h) {t : ℕ} (ht : h ≤ t) :
    Shows g b x l C t := fun i j hj => (hb i j hj).weaken le_rfl ht

def shelves (l : Stands D Y e) (b : Display A Y)
    (y : Code A (Forecast.Rows m)) (j : Y.nodes) : Shelf A m :=
  { keys := Frame.RealSlot (l j).labels
    finite := inferInstance
    column := Frame.pos (l j).labels
    order := fun t => columnKey (e t.val)
    bank := fun i t => Forecast.project Y.cover (b (some j)) y i (Frame.pos (l j).labels t) }

theorem Shows.equips [DecidableEq I] {k H : ℕ} {U : Matrix I (Line m) K}
    {a : D K} (hb : Shows g b x l C h) (hl : Staged g l a U H)
    (hv : Y.forest.Valid C (W*v) W)
    (hy : Cost g y x (PredictionCode.measured Y.cover.parent C (W*v) (levels m)) 0 h) :
    Reserve.Equipped Y g x (shelves l b y) (C*Y.forest.Q C (W*v)) e U k 20 (4*h+7) := by
  intro j _
  refine ⟨(Frame.count_le _).trans (inside_bound _ _),(hl j).hits,?_⟩
  intro i hi t
  have ht : Frame.pos (l j).labels t ∈ Frame.columns (l j).labels :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact Meso.Cache.projected hv hy ht (fun k hk =>
    hb (some j) (i,k) (Finset.mem_product.mpr ⟨in_lines.mpr hi,hk⟩))

end Rank2.Forest.Canvas
