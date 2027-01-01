import FastLDMI.Global.Finder.Veneer

/-! # The full physical branch update before restricting to a price class -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Shadow
open Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {l : ℤ} {n b γ L : ℕ} {v : Axis V}
    {E X A D T : Matrix V V K} {φ η : V → K} {t : V → ℤ}
    {u : Record V K} {m : Heavy.Machine V K}

/-- A rank-one operation computed from one extra forward use of the
pure machine on the physical functional. -/
def jump (k p : V) (t : V → ℤ) (l : ℤ) (u : Record V K)
    (f g : V → K) :=
  shave k (trim k t l (baseRow k p u f g)) (pureRows k p u f)

namespace Chosen
variable (e : Chosen k p s B f r q E X φ u t)
include e

theorem ready :
    Prepared k t q φ (pureRows k p u f * E) (pureRows k p u f * X) := by
  exact ⟨e.projected,e.physical,e.result.pivot,by rw [← mulVec_mulVec,e.fixed,e.read]⟩

omit e in
theorem assigned_eq (k p : V) (u : Record V K) (f : V → K) (X : Matrix V V K) :
    assigned k (pureRows k p u f * X) = extendRows k X u := by
  ext i j
  by_cases n : i = k
  · rw [n,assigned,of_apply,if_pos rfl,extendRows_row,if_pos rfl]
  rw [assigned,of_apply,if_neg n,extendRows_row,if_neg n,liftArm]
  have z : (pureRows k p u f * X) i = u.vector i ᵥ* X := by
    funext y
    rw [mul_apply,vecMul,dotProduct]
    simp [pureRows,n]
  rw [z]

theorem arm (pos : 0 < l) :
    Rows (grow t k l) (grow q k l)
      (jump k p t l u f (E *ᵥ φ) * E * (fan k φ)ᵀ)
      (extendRows k X u) := by
  have h := e.ready.projected pos
  rwa [assigned_eq,supplement,← shave_right,← mulVec_mulVec,pure_apply] at h

end Chosen

theorem jump_apply (k p : V) (t : V → ℤ) (l : ℤ) (u : Record V K)
    (f g x : V → K) (i : V) :
    (jump k p t l u f g *ᵥ x) i =
      baseRow k p u f x i - trim k t l (baseRow k p u f g) i * baseRow k p u f x k := by
  rw [jump,shave_vec,pure_apply]

end Shadow

end
end FastLDMI.Global.Finder
