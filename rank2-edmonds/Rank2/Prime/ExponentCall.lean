import Rank2.Prime.ExponentExact
import Rank2.Prime.ExponentPeak

/-! Dispatch a second recovery over the original field, then decode the pair of masks.
No arithmetic operation is needed for decoding a multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Code Run

variable {n p m k r b w : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {g : Gauge K} {y : Primal.Report n p m} {s t : Support m}
    {q : Solver (side n m) (side p m) m} {u : Primal.Proc n p m k}
    {h b₁ b₂ w₁ w₂ : ℕ}

abbrev Vector (m : ℕ) := Table (Fin m) Index

def output (m : ℕ) : Code (Both (Mask m) (Mask m)) (Vector m) :=
  .tab fun i => .cond (atIdx .fst i)
    (.cond (atIdx .snd i) (.number 1) (.number 2)) (.number 0)

theorem output_ok (g : Gauge K) (s t : Support m) :
    Meets ((output m).run (height g) (s,t)) (digit s t) (m*9) 0 := by
  rw [show m*9 = Fintype.card (Fin m)*(7+2) by simp]
  apply Code.tab_meets (w := 7)
  intro i
  cases hs : s i <;> cases ht : t i <;>
    simp [atIdx,digit,Code.run,Meets,Run.bind,Run.pure,Run.step,hs,ht]

abbrev Decode (n p m : ℕ) := Code (Source n p m) (Vector m)

def again (q : Solver (side n m) (side p m) m) : Decode n p m :=
  .seq (.pair label (.seq (build n p m) (.seq q .snd))) (output m)

def againW (n p m w : ℕ) := buildW n p m + w + m*9

def Finishes (a : Data n p m K) (y : Primal.Report n p m)
    (R : Run (Fin m → ℕ)) (w b : ℕ) :=
  ∃ h, Exact a y h ∧ Meets R h w b

theorem again_ok (ha : InputBound g b a) (hy : Primal.Recorded a y)
    (ho : Optimal (input a y) (q.run (height g) (input a y)).val.2)
    (hw : (q.run (height g) (input a y)).work ≤ w)
    (hb : (q.run (height g) (input a y)).peak ≤ h) :
    Finishes a y ((again q).run (height g) (a,y)) (againW n p m w) (b+5+h) := by
  have hu : Meets (q.run (height g) (input a y))
      (q.run (height g) (input a y)).val w h := ⟨rfl,hw,hb⟩
  have hv : Meets ((label : Code (Source n p m) _).run (height g) (a,y)) y.2.1 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hs := Code.seq_meets hu (show
    Meets ((Code.snd : Code (Both Index (Mask m)) _).run (height g) (q.run (height g) (input a y)).val)
      (q.run (height g) (input a y)).val.2 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
  have ht := Code.pair_meets hv (Code.seq_meets (build_ok ha y) hs)
  exact ⟨_,extract hy ho,(Code.seq_meets ht (output_ok ..)).weaken
    (by unfold againW; omega) (by omega)⟩

def zeros (n p m : ℕ) : Decode n p m := .tab fun _ => .number 0

theorem zeros_ok (g : Gauge K) (hy : Primal.Recorded a y) (hz : ¬(0 < n ∧ 0 < p)) :
    Finishes a y ((zeros n p m).run (height g) (a,y)) (m*3) 0 := by
  refine ⟨_,trivial_size hy hz,?_⟩
  rw [show m*3 = Fintype.card (Fin m)*(1+2) by simp]
  exact Code.tab_meets (w := 1) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)

end Rank2.Exponent

