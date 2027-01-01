import FastLDMI.TS2.Transfer.Firm

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Pulse (ref read put tab mask bit roll bind_val bind_time ref_val ref_time tab_val tab_le
  test test_val test_time mask_val mask_le roll_val roll_le fill fill_val fill_time cell cell_val cell_time)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype I] [DecidableEq I] {s : Slots V} {B : Matrix V V K}
    {h : V → V} {f r : V → K} {D E : Finset V} {u : Axis V} {p : Strip.Rig I (V ⊕ V)}
    {m n k l N : ℕ} {β : MM.Bank}
open Pulse (invoke invoke_val invoke_time)
variable {e : V ≃ Fin n} {x : Bed V K} {X : Info V K}

def contact (β : MM.Bank) (a : Axis V) (e : V ≃ Fin n) (x : Bed V K) (G : Matrix V V K) := do
  let R ← ref e.symm
  let H ← Projection.clip (Strip.fin n) R G
  let T ← Strip.array e G
  let F ← price e x
  let Y ← invoke (TimeSplit.run β F T)
  let Z ← invoke (TimeSplit.run β H Y)
  Projection.clip a e Z

theorem contact_val (g : β.Good) (a : Axis V) (e : V ≃ Fin n) (x : Bed V K)
    (X : Info V K) :
    (contact β a e x X.grade).val = X.contact x id := by
  simp only [contact,bind_val,ref_val,Projection.clip_val,Strip.array_val,price_val,
    invoke_val,TimeSplit.run_eq g,submatrix_mul_equiv,submatrix_submatrix]
  ext i j
  simp only [submatrix_apply,Function.comp_apply,Equiv.symm_apply_apply]
  rw [← gram_eq]
  rfl

theorem contact_time (g : β.Good) (a : Axis V) (e : V ≃ Fin n) (x : Bed V K) (G : Matrix V V K) :
    (contact β a e x G).time ≤ 35 + 32*n + 94*n^2 + 2*TimeSplit.time β K n n n := by
  let A := (Projection.clip (Strip.fin n) e.symm G).val
  let F := (price e x).val
  let T := (Strip.array e G).val
  have i := Projection.clip_time (Strip.fin n) e.symm G
  have j := Strip.array_time e G
  have k := price_time e x
  have d := Projection.clip_time a e (A * (F*T))
  rw [Strip.axis a e] at d
  rw [Strip.fin_len] at i
  unfold A F T at d
  simp only [contact,bind_time,ref_val,ref_time,invoke_time,invoke_val,TimeSplit.run_eq g]
  linarith only [i,j,k,d]


end
end FastLDMI.TS2.Transfer
