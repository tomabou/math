import Rank2.Internal.RootTable

/-! Common certified input to the atomic solvers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {m d h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {a : Left m K} {C : Mid m K} {b : Right m K} {z : Fin d → K}

structure Admissible (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  bound : 2 ≤ h
  low : Low g h (DenseRaw d m) (normalized z a C b)
  symbols : Function.Injective z
  pairwise : Local a C b (Support.all m)
  active : Active a b (Support.all m)
  prime : Atomic (system pairwise active) Set.univ
  linked : Linked (system pairwise active) Set.univ

omit [DecidableEq K] in
theorem Admissible.alphabet (ha : Admissible g h z a C b) : Stage.Alphabet g h z :=
  ⟨ha.symbols,ha.low.1.1⟩

def Whole (W : Cells m K) (k : Fin m) := ∀ i, i ≠ k → W i k 1 0 ≠ 0

def NoCenter (W : Cells m K) := ∀ k, ¬Whole W k

end Rank2.Internal.Cut

namespace Rank2.Internal.Star.Board
open Cut
open RootCell (leafF weightF tableF)

abbrev Selection (d m : ℕ) := Both (DenseRaw d m) (AddrV m)
abbrev Enlarged (d m : ℕ) := Both (Selection d m) (TableW m)

variable {m d h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {a : Left m K} {C : Mid m K} {b : Right m K} {z : Fin d → K}
    {W : Cells m K} {k : Fin m} {D : Wire} {X : D K} {P : Code D (TableW m)}

def liftTable (P : Code D (TableW m)) : Code D (MatrixW m) :=
  .matrix fun i j => ((P.atIdx i.1).atIdx j.1).get i.2 j.2

def liftW (m : ℕ) := Code.matCost (m*2) (m*2) 8

theorem lift_ok (hp : Cost g P X W 0 h) :
    Cost g (liftTable P) X (expand W) (liftW m) h := by
  rw [liftW,← Book.line_card]
  exact Cost.matrix (fun i j => ((hp.get i.1).get j.1).cell i.2 j.2)

omit [DecidableEq K] in
theorem prime_of_hub {A : Mid m K} (hh : Hub A k) (hp : Prime (block A) (leaves k)) :
    Prime (face A k) (leaves k) := by
  intro S hs hu
  apply hp S hs
  intro i hi j hj t ht
  rw [Identical,← hh.face (hs hi) ht.1,← hh.face (hs hj) ht.1,
    ← hh.face ht.1 (hs hi),← hh.face ht.1 (hs hj)]
  exact hu i hi j hj t ht

def populate (d m : ℕ) : Code (Enlarged d m) (Request d m) :=
  let A : Code (Enlarged d m) (Raw d m) := .seq (.seq .fst .fst) .fst
  let R : Reader (Enlarged d m) m := Reads.dense (.seq (.seq .fst .fst) .snd)
  let c : SiteAddr (Enlarged d m) m := .seq .fst .snd
  .pair A (.pair (.pair (A.seq .fst) (.pair (leafF c)
      (.pair c (collect (Reads.normalize (Reads.dense .snd) c)))))
    (.pair (weightF R c) (.pair (liftTable .snd) ((A.seq .snd).seq .snd |>.seq .fst))))

def assemble (d m : ℕ) : Code (Selection d m) (Request d m) :=
  .keep (tableF (Reads.dense (.seq .fst .snd)) .snd) (populate d m)

def populateW (m : ℕ) :=
  m*48+(16+collectW m (Reads.normW 34))+(m*40+liftW m)

def assembleW (m : ℕ) := collectW m RootCell.fee + populateW m
def assembleH (h : ℕ) := Reads.normH (RootCell.peak h)

end Rank2.Internal.Star.Board
