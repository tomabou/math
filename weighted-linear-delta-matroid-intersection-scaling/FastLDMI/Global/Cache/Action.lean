import FastLDMI.Global.Cache.Packed

/-! # Charged coordinate permutations before and after the congruence -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Cache
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {T I W V K : Type} [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq I] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Unroll.Path P D s} {e : V ≃ Fin n} {d : Axis V}
  {A : Store V K} {L X : Matrix V V K} {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

theorem transport (e : V ≃ Fin n) (L X : Matrix V V K) :
    (Table.inBasis (L.submatrix e.symm e.symm) (-(X.submatrix e.symm e.symm))).submatrix e e =
      Table.inBasis L (-X) := by
  have p : -(X.submatrix e.symm e.symm) = (-X).submatrix e.symm e.symm := rfl
  rw [p,Table.inBasis,inv_submatrix_equiv,transpose_submatrix,submatrix_mul_equiv,
    submatrix_mul_equiv]
  ext i j
  simp only [submatrix_apply,Equiv.symm_apply_apply,Table.inBasis]

def action (d : Axis V) (e : V ≃ Fin n) (g : Kernels) (L X : Matrix V V K) := do
  let r ← ref e.symm
  let Z ← Redo.reindex (slots n) r L
  let A ← Redo.reindex (slots n) r X
  let Y ← applyBasis g Z A
  Redo.reindex d e Y

private theorem action_bound {x y t m c : ℕ} (b : x ≤ 6+n*(8+n*19))
    (a : y ≤ 6+n*(8+n*19)) (h : t ≤ c) (q : m ≤ 6+n*(8+n*19)) :
    1+1+(x+1+(y+1+(t+1+m))) ≤ 90*(n+1)^2 + c := by
  nlinarith only [a,b,h,q,Nat.zero_le n,Nat.zero_le (n^2)]

theorem action_spec (r : Scale g ε S U B C n k N H M u a)
    (d : Axis V) (e : V ≃ Fin n) (L X : Matrix V V K) (s : IsUnit L.det) :
    let y := action d e g L X
    y.val = Table.inBasis L (-X) ∧ y.time ≤ 90*(n+1)^2 + fee B C ε N n u := by
  have p : IsUnit (L.submatrix e.symm e.symm).det := by rw [det_submatrix_equiv_self]; exact s
  obtain ⟨w,t⟩ := square_spec r _ (X.submatrix e.symm e.symm) p
  have b := reindex_le (slots n) e.symm L
  have c := reindex_le (slots n) e.symm X
  have m := reindex_le d e (Table.inBasis (L.submatrix e.symm e.symm)
    (-(X.submatrix e.symm e.symm)))
  rw [slots_len] at b c
  rw [Redo.size d e] at m
  simp only [action,bind_val,bind_time,ref_val,ref_time,Redo.reindex_val,w]
  exact ⟨transport e L X,action_bound b c t m⟩

end
end FastLDMI.Global.Cache
