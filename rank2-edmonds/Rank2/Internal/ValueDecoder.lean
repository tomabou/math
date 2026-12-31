import Rank2.Internal.ValueSample

/-! A single second recovery provides the mask used by the exponent decoder
and by the signed coefficient evaluator. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Pencil Exponent Code Run

variable {n p m b w v B H h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {g : Gauge K} {y : Primal.Report n p m}
    {q : Solver (side n m) (side p m) m} {d : Numerical (Dim n m) (Dim p m)}

abbrev Term (m : ℕ) := Both (Exponent.Vector m) Scalar
abbrev Decoder (n p m : ℕ) := Code (Source n p m) (Term m)

def rerun (q : Solver (side n m) (side p m) m) (d : Numerical (Dim n m) (Dim p m)) :
    Decoder n p m :=
  .keep ((build n p m).seq (q.seq .snd))
    (.pair ((.pair (.seq .fst label) .snd : Code (Snapshot n p m) _).seq (output m))
      ((snapshot n p m).seq d))

def time (n p m w v : ℕ) := againW n p m w + buildW n p m + v

def Finishes (a : Data n p m K) (y : Primal.Report n p m)
    (x : Run (Term m K)) (w b : ℕ) :=
  ∃ d c, Certified a y d c ∧ Meets x (d,c) w b

theorem rerun_ok (hd : Evaluates d v B H) (ha : InputBound g b a)
    (hy : Primal.Recorded a y)
    (ho : Optimal (input a y) (q.run (height g) (input a y)).val.2)
    (hw : (q.run (height g) (input a y)).work ≤ w)
    (hb : (q.run (height g) (input a y)).peak ≤ h) :
    Finishes a y ((rerun q d).run (height g) (a,y)) (time n p m w v)
      (b+5+h+Elim.limit B (b+5) H) := by
  let t := (q.run (height g) (input a y)).val.2
  obtain ⟨i,j,hi,hc⟩ := certificate hy ho
  have hu : Meets (q.run (height g) (input a y))
      (q.run (height g) (input a y)).val w h := ⟨rfl,hw,hb⟩
  have hs := seq_meets hu (show
    Meets ((Code.snd : Code (Both Index (Mask m)) _).run (height g) (q.run (height g) (input a y)).val)
      t 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
  have ht := seq_meets (build_ok ha y) hs
  have hv : Meets
      ((Code.pair (.seq .fst label) .snd : Code (Snapshot n p m) _).run (height g) ((a,y),t))
      (y.2.1,t) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hx := seq_meets hv (output_ok g y.2.1 t)
  have ⟨hp,hm⟩ := snapshot_ok ha y t
  have hz := seq_meets hp (hd K g _ _ hm hi)
  exact ⟨_,_,hc,(keep_meets ht (pair_meets hx hz)).weaken
    (by unfold time againW; omega) (by omega)⟩

def empty (n p m : ℕ) : Decoder n p m :=
  .pair (zeros n p m) (.lit true)

theorem empty_ok (g : Gauge K) (hy : Primal.Recorded a y) (hz : ¬(0 < n ∧ 0 < p)) :
    Finishes a y ((empty n p m).run (height g) (a,y)) (m*3+1) 2 := by
  have hc : Meets ((Code.lit true : Code (Source n p m) Scalar).run (height g) (a,y)) 1 1 2 :=
    ⟨rfl,le_rfl,height_one g⟩
  have hd : Meets ((zeros n p m).run (height g) (a,y)) (fun _ => 0) (m*3) 0 := by
    rw [show m*3 = Fintype.card (Fin m)*(1+2) by simp]
    exact Code.tab_meets (w := 1) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  exact ⟨_,_,degenerate hy hz,pair_meets hd hc⟩

end Rank2.Value
