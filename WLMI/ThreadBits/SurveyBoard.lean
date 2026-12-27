import WLMI.ThreadBits.SurveyScale
import WLMI.ThreadBits.SurveyFields
import WLMI.ThreadBits.WideBasis

/-! # Common scales for all the data on a board, including inactive cells -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}


open Twin (vec same pair)

abbrev frame (C : Machine K) (n r : ℕ) :=
  pair (vec (Fin n) (vec (Fin r) (shadow C)))
    (pair (vec (Fin r) (vec (Fin n) (shadow C)))
      (pair (vec (Fin n) (vec (Fin r) (shadow C)))
        (pair (Wide.positions n r) (pair (Dense.colors n) (vec (Fin n) (shadow C))))))

abbrev factorsLink (C : Machine K) (n r : ℕ) :=
  pair (vec (Fin n) (vec (Fin (r+r)) (shadow C))) (vec (Fin n) (vec (Fin (r+r)) (shadow C)))

def boardFee (C : Machine K) (b i : ℕ) :=
  plus C b (plus C b (plus C b (i+i+C.g.loss)))

theorem shadowGood {z w : K} (h : C.g.short b (w*z)) :
    Good C w b ((shadow C).repr z) := by
  simp only [shadow,Twin.base,Twin.includeScalar_self,good_field]
  exact h

theorem matrix (A : Mat K n r) (h : Table C.g A b) :
    Sized C b ((vec (Fin n) (vec (Fin r) (shadow C))).repr A) := by
  obtain ⟨w,hw,hv,hm⟩ := h
  exact ⟨w,hw,hv,good_array.mpr fun i => good_array.mpr fun j => shadowGood (hm i j)⟩

theorem board {D : Board K n r} (h : Wide.Held C n r b i D) :
    Sized C (boardFee C b i) ((frame C n r).repr D) := by
  apply Sized.pair (matrix D.X h.front)
  apply Sized.pair (matrix D.Y h.back)
  apply Sized.pair (matrix D.Z h.spare)
  obtain ⟨w,hw,hv,hm⟩ := h.diagonal
  exact ⟨w,hw,hv,good_prod.mpr ⟨good_array.mpr (fun _ => good_nat),good_prod.mpr
    ⟨good_array.mpr (fun _ => good_bit),good_array.mpr (fun j => shadowGood (hm j))⟩⟩⟩

theorem fromBoard (L : Laws C) (R : RunsPair C) (D : Board K n r)
    (h : Wide.Held C n r b i D) :
    C.safe (boardFee C b i+1) (tree (Recover.fieldsCode (K:=K) (n:=n) (r:=r)).program)
      ((Wide.board C n r).repr D) ∧
    Sized C (square C (boardFee C b i)) ((factorsLink C n r).repr (Recover.fields D)) := by
  obtain ⟨w,hw,hv,hx⟩ := board h
  obtain ⟨charge,good⟩ := Quad.value (fields L R)
    (Twin.Proofs.WLMI.Recover.fieldsCode (shadow C)) hw hv (x:=D) hx
  rw [(Recover.fieldsCode.spec D).1] at good
  have he : convert C (frame C n r) = Wide.board C n r := by
    simp only [frame,Wide.board,Wide.positions,Dense.colors,Inverse.matLink,convert_pair,
      convert_vec,convert_base]
    rfl
  rw [← he]
  exact ⟨charge,w*w,mul_ne_zero hw hw,square_scale (C:=C) hv,good⟩

end WLMI.ThreadBits.Scanning
