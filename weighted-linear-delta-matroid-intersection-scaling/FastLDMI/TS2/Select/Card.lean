import FastLDMI.TS2.Select.Chosen

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Select

open Oracle Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] [DecidableEq K] {m n k c l N C : ℕ}
    {w : Fin m → ℕ} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f y : Fin m → K}
    {X : Matrix (Fin n) (Fin m) K} {P : Front.Picks (Fin n) K m}
    {D : Finset (Fin m)} {R : Finset (Fin n)}
    {o : Axis (Fin n)} {a : Axis (Fin m)}
    {i : Fin n} {j : Fin P.length} {u b : Fin m}

def augment (u : Fin m) (X : Matrix (Fin n) (Fin m) K) (P : Front.Picks (Fin n) K m) :
    Matrix (Unit ⊕ Fin P.length) (Fin m) K :=
  Matrix.of (Sum.elim (fun _ => Star.unitVec K u) fun j => X (Front.code P j))

namespace Picked
variable (t : Picked s B f w N Q X P)
include t

theorem injective (a : f u ≠ 0) :
    Function.Injective (augment u X P).mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro y z
  have e : y u = 0 := (Star.unit_dot _ _).symm.trans (congrFun z (inl ()))
  obtain ⟨c,rfl⟩ := t.spans (y:=y) (fun j => congrFun z (inr j))
  rw [(mul_eq_zero.mp e).resolve_right a,zero_smul]

theorem surjective (a : f u ≠ 0) :
    Function.Surjective (augment u X P).mulVecLin := by
  intro v
  obtain ⟨x,h⟩ := t.choice.free (v ∘ inr)
  let c := (v (inl ()) - x u) / f u
  refine ⟨x+c • f,?_⟩
  funext i
  rcases i with ⟨⟩|j
  · change Star.unitVec K u ⬝ᵥ (x+c • f) = _
    rw [Star.unit_dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ a]
    ring
  change X (Front.code P j) ⬝ᵥ (x+c • f) = _
  rw [dotProduct_add,dotProduct_smul,t.orth,smul_zero,add_zero,h]
  rfl

theorem card : m = P.length+1 := by
  obtain ⟨u,x⟩ := Function.ne_iff.mp t.full.source
  have h := (LinearEquiv.ofBijective (augment u X P).mulVecLin
    ⟨t.injective x,t.surjective x⟩).finrank_eq
  simpa [Module.finrank_pi,Nat.add_comm] using h

end Picked

end Select

end
end FastLDMI.TS2
