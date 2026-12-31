import Rank2.Internal.SolveBoard

/-! Executable two-coordinate normalization and the common input
used by all atomic cases. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Frag Bundle
open Rank2.Internal.Star (TableW)

abbrev DenseRaw (d m : ℕ) := Both (Raw d m) (TableW m)
abbrev RawSolver (d m : ℕ) := Code (DenseRaw d m) (Prediction m)

variable {m d k h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {a : Left m K} {C : Mid m K} {b : Right m K} {z : Fin d → K}

def restrictRaw (σ : Fin k → Fin m) : Code (Instance m) (Instance k) :=
  .pair (.matrix (fun _ q => .get .fst () (atLine σ q)))
    (.pair (.matrix (fun p q => .get (.seq .snd .fst) (atLine σ p) (atLine σ q)))
      (.matrix (fun p _ => .get (.seq .snd .snd) (atLine σ p) ())))

def restrictW (k : ℕ) := Read.dataW k 4

theorem restrictRaw_ok (σ : Fin k → Fin m)
    (ha : Small g h a) (hc : Small g h C) (hb : Small g h b) :
    Cost g (restrictRaw σ) (a,C,b) (subL σ a,subB σ C,subR σ b) (restrictW k) h := by
  let X : Instance m K := (a,C,b)
  have hp := Cost.fst (B := Mat Unit (Line m)) (D := Both (Mat (Line m) (Line m))
    (Mat (Line m) Unit)) (g := g) (h := h) (y := a) ha (C,b)
  have hq := Peek.snd (A := Mat Unit (Line m)) (B := Both (Mat (Line m) (Line m))
    (Mat (Line m) Unit)) g a (C,b)
  have hl := Cost.matrix (M := subL σ a)
    (p := fun _ q => .get (.fst : Code (Instance m) _) () (atLine σ q))
    (fun _ q => hp.cell () (atLine σ q))
  have hm := Cost.matrix (M := subB σ C)
    (p := fun p q => .get (.seq .snd .fst : Code (Instance m) _) (atLine σ p) (atLine σ q))
    (fun p q => (hq.left.cost (h := h) hc).cell (atLine σ p) (atLine σ q))
  have hr := Cost.matrix (M := subR σ b)
    (p := fun p _ => .get (.seq .snd .snd : Code (Instance m) _) (atLine σ p) ())
    (fun p _ => (hq.right.cost (h := h) hb).cell (atLine σ p) ())
  have he := hl.pair (hm.pair hr)
  rw [Book.line_card,Fintype.card_unit,max_self,max_self] at he; exact he

def normalBox : Code (Instance 2) Star.Box :=
  .matrix ((Tableau.extract .arg).normalF 0 1)

theorem normalBox_eq (σ : Fin 2 → Fin m) :
    val normalBox (subL σ a, subB σ C, subR σ b) = Rect.normal a C b (σ 0) (σ 1) := by
  have he := Tableau.models_of (A := Instance 2) (p := .arg)
    (a := subL σ a) (C := subB σ C) (b := subR σ b)
    (x := ((subL σ a,subB σ C,subR σ b) : Instance 2 K)) rfl
  exact he.normal 0 1

def rawCell (i j : Fin m) : Code (Instance m) Star.Box :=
  .seq (restrictRaw ![i,j]) normalBox

def cellsW := restrictW 2+cap normalBox
def cellsH (h : ℕ) := max h (cap normalBox*(h+1))

theorem rawCell_ok (ha : Small g h a) (hc : Small g h C) (hb : Small g h b)
    (i j : Fin m) :
    Cost g (rawCell i j) (a,C,b) (Rect.normal a C b i j) cellsW (cellsH h) := by
  have he := (restrictRaw_ok ![i,j] ha hc hb).fixed normalBox
  rw [normalBox_eq] at he; exact he

def prepareRaw (d m : ℕ) : Code (Raw d m) (DenseRaw d m) :=
  .pair .arg (.seq .snd (.tab fun i => .tab (rawCell i)))

def prepareW (m : ℕ) := Star.collectW m cellsW

def normalized (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K) :
    DenseRaw d m K := ((z,a,C,b),Rect.normal a C b)

theorem prepareRaw_ok (hz : Stage.Alphabet g h z)
    (ha : Small g h a) (hc : Small g h C) (hb : Small g h b) :
    Cost g (prepareRaw d m) (z,a,C,b) (normalized z a C b) (prepareW m) (cellsH h) := by
  have hp := Cost.arg (A := Raw d m) (x := (z,a,C,b)) (g := g) (h := h) ⟨hz.2,ha,hc,hb⟩
  have he := Cost.table (I := Fin m) (B := Table (Fin m) Star.Box) (v := Rect.normal a C b)
    (p := fun i => .tab (rawCell i))
    (fun i => Cost.table (I := Fin m) (B := Star.Box) (v := Rect.normal a C b i)
      (p := rawCell i) (rawCell_ok ha hc hb i))
  rw [Fintype.card_fin] at he
  exact (hp.pair (he.pull (Peek.snd (A := Point d) (B := Instance m)
    g z (a,C,b)))).weaken (by unfold prepareW Star.collectW; omega) (by unfold cellsH; omega)

end Rank2.Internal.Cut
