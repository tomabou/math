import FastLDMI.Response.Batch

/-! # Input to the adaptive normalization -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Response
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {N : Matrix V V K}
  {w : Path P D s} {j : Fin k}

def send (e : V ≃ Fin n) (R : Matrix (Fin k) V K) (U : Matrix V V K) : Rect K k n :=
  (R*U).submatrix id e.symm

abbrev first (w : Path P D s) := Ground.turn D (w.L 0)

abbrev began (w : Path P D s) (Q : Input V K) :=
  Ground.bottom P Q D (w.x 0) (w.L 0)

theorem leaves (w : Path P D s) (u : Switch P Q D) :
    Ground.Leaves P Q D (w.x 0) (w.L 0) := ⟨u,w.valid 0,w.bottom⟩

theorem old_local (w : Path P D s) (j : Fin k) :
    Borderless (fun i => i ∈ (s j).scope) (w.L (j.val+1)) := by
  intro i k a
  dsimp only
  rw [(w.step j).scope,(w.step j).scope,(w.valid _).block a]

theorem new_local (w : Path P D s) (j : Fin k) {t : ℕ} (h : t ≤ j.val)
    (l : LocalTo (w.x t).m N) : Borderless (fun i => i ∈ (s j).scope) N :=
  fun _ _ n => (w.step j).closed (w.later (l n) h j.isLt.le)

omit [DecidableEq V] in
theorem send_at (e : V ≃ Fin n) (R : Matrix (Fin k) V K) (U : Matrix V V K) (i : Fin k) :
    send e R U i ∘ e = R i ᵥ* U := by
  ext j
  simp only [send,Function.comp_apply,submatrix_apply,id,Equiv.symm_apply_apply,
    Matrix.mul_apply,vecMul,dotProduct]

namespace Answers
variable (h : Answers w R) (u : Switch P Q D)
include h u

theorem nonzero (e : V ≃ Fin n) : Adapt.Nonzero (send e R (first w)⁻¹) := by
  intro i z
  have a := (h i).nonzero (w.step i).hub ((w.valid _).unit u.old) (old_local w _)
  apply row_ne (leaves w u).invertible a
  rw [← send_at e,z]; rfl

theorem support (e : V ≃ Fin n) : (limits e s).Support (send e R (first w)⁻¹) := by
  intro i j t
  obtain ⟨r,rfl⟩ := e.surjective j
  rw [limits_at,Equiv.symm_apply_apply]
  by_contra g
  apply t
  have f := row_support (new_local w i (Nat.zero_le _) (leaves w u).block) (h i).support
  rw [← send_at e] at f
  exact f r g

end Answers
end
end FastLDMI.Response
