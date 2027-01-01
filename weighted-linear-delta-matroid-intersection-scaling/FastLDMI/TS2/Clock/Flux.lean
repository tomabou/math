import FastLDMI.TimeSplit.PanelCost
import FastLDMI.TS2.Strip.Packed
import FastLDMI.TS2.Buckets.Rank

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Clock

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a b c n m l d r D C : ℕ} {δ : MM.Bank}

abbrev Row (a : ℕ) (K : Type) := Fin a → K
abbrev Edit (a : ℕ) (K : Type) := Row a K × Row a K
abbrev Msg (a : ℕ) (K : Type) := List (Row a K)
abbrev Edits (a : ℕ) (K : Type) := List (Edit a K)
abbrev Surface (a : ℕ) (K : Type) := Matrix (Fin a) (Fin a) K

def delta (E : Edits a K) : Surface a K :=
  (E.map fun e => vecMulVec e.1 e.2).sum

theorem delta_append (E F : Edits a K) :
    delta (E ++ F) = delta E + delta F := by simp [delta]

@[simp] theorem delta_nil : delta (a:=a) (K:=K) [] = 0 := rfl

theorem delta_cons (e : Edit a K) (E : Edits a K) :
    delta (e :: E) = vecMulVec e.1 e.2 + delta E := by simp [delta]

def cols (e : Fin d → Edit a K) := Matrix.of fun i j => (e j).1 i
def rows (e : Fin d → Edit a K) := Matrix.of fun i => (e i).2
def questions (q : Fin r → Row a K) := Matrix.of fun i j => q j i

theorem delta_eq (E : Edits a K) : delta E = cols E.get * rows E.get := by
  have h := List.map_ofFn E.get (fun e => vecMulVec e.1 e.2)
  rw [List.ofFn_get] at h
  rw [delta,h,List.sum_ofFn]
  ext i j
  simp [cols,rows,vecMulVec,Matrix.sum_apply,Matrix.mul_apply]

def replies (G : Surface a K) (Q : Msg a K) := Q.map G.mulVec

theorem reply_eq (E : Edits a K) (Q : Msg a K) :
    List.ofFn (fun i => (cols E.get * (rows E.get * questions Q.get))ᵀ i) =
      replies (delta E) Q := by
  rw [←Matrix.mul_assoc,←delta_eq]
  have h := List.map_ofFn Q.get (delta E).mulVec
  rw [List.ofFn_get] at h
  rw [replies,h]
  rfl

end Clock

end
end FastLDMI.TS2
