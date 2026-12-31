import Rank2.Large.Return

/-! A fresh backward trace starts at a single failing row, selected
from the measured endpoint by its reported address. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Scheme Reporter LevelKernels

variable {d m a b h k s l n w H G v f q : ℕ} {I J K O T B : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype T] [Online.Address T]
  [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {z : Fin d → K}
  {P Z : Matrix (Line m) (Line m) K} {L : Matrix O (Line m) K}
  {u : LevelKernels d m a s T} {C : Batches m B k} {F : Labels B m} {Y : B → Finset J}
  {V : Submodule K (Line m → K)} {i : Fin m} {j : O}

def seed (k' : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (C : Batches m B k) (p : Zones (Fin m)) (F : Labels B m) (Y : B → Finset J)
    (i : Fin m) (j : O) : Flow (α.Job d O) (LineRow m) (Answer m) :=
  (retry k' u α C p i [] F Y O).pre
    (.pair .arg (.seq .fst (getRows (fun _ : Unit => j) id)))

def seedWork (m : ℕ) := matCost 1 (m*2) 4

omit [Online.Address T] in
theorem seed_ok (k' : Scheme n w H G) (hs : Reach.Structure) (hz : Stage.Alphabet g b z)
    (hf : Capacity u n w p e x Z L g f h l v)
    (hb : Available C n p x F Y P Z g v)
    (hi : Fails p i j e x.center Z L) (q : ℕ) (V : Submodule K (Line m → K)) :
    ∃ A o, Solved p L x.center e.rhs Z V A o ∧
      Priced g (q+1) (width u n H G b h (q+1)) A o ∧
      Flow.Holds (seed k' u α C p F Y i j) (height g) (x.job L z P) A o
        (seedWork m + retryWork u w f) (retryPeak u n H G b h (width u n H G b h q)) := by
  have ha : Row.Short g (width u n H G b h q) (Review.oneRow L j) := by
    have hl : Small g h (Review.oneRow L j) := (hf.low.mono hf.small).submatrix _ _
    have hs : Row.Short g (vol (m*2+1) h) (Review.oneRow L j) :=
      hl.panel (by rw [Fintype.card_unit]; omega) (by rw [line_size]; omega)
    exact hs.mono (Nat.le_add_right ..)
  obtain ⟨A,o,ho,hp,hr⟩ := retry_ok k' hs hz hf hb (hi.focus hf.survey.valid) ha
    (show ([] : List (Fin m)).length ≤ q from Nat.zero_le _)
  have hx : Meets ((Code.arg : Code (α.Job d O) _).run (height g) (x.job L z P))
      (x.job L z P) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hl : Reads g (Code.fst : Code (α.Job d O) _) (x.job L z P) L 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ht := seq_meets hl (rectangular_take g L (fun _ : Unit => j) id)
  rw [Fintype.card_unit,line_size] at ht
  rw [width_next]
  exact ⟨A,o,Or.inr ho,hp,(hr.pre (pair_meets hx ht)).weaken
    (by unfold seedWork; omega) (by omega)⟩

def blank {W : Wire} (m : ℕ) : Code W (LineRow m) :=
  matrix fun _ _ => .lit false

omit [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype T] [Online.Address T] [DecidableEq I] [DecidableEq J] in
theorem blank_ok (g : Gauge K) (m : ℕ) {W : Wire} (x : W K) :
    Reads g (blank m) x (0 : Matrix Unit (Line m) K) (seedWork m) 2 := by
  unfold seedWork
  rw [←Fintype.card_unit,←line_size]
  apply matrix_meets
  intro i j
  exact ⟨rfl,show 1 ≤ 4 by decide,height_zero g⟩

end Rank2.Large.Site
