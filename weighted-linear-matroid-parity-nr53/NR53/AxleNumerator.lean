import NR53.StrandDisplay
import NR53.StrandBallot

/-! A local read recovers the coordinate used in the pivot ratio. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {hub seen key : Mem ℕ} {win : Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ}

open Skew Skew.Hubs
variable {U H₀ : Type} [Fintype H₀] [Fintype U] {D : Family F (Fin n) U}
  {R : Hubs D H₀} {E : R.Resolution} {M : Table F H₀ (Fin n)}
  {L : Posted F (Fin n)} {x y : Fin n}
  {z : MapData F} {g : Guide E}

variable {k₀ : H₀}

def measure (a : Front.Data F) (i : ℕ) (b : Front.Card F) :=
  if i = b.1.1 then (1:F) else if b.1.2.2 then
    Front.read a b i / Front.read a b b.1.1 else 0

def weight (z : MapData F) (i : ℕ) := measure z.1 i (lookup z.1 z.2 i)

theorem weight_norm (z : MapData F) (i : ℕ) : weight z i = rawNorm z i := by
  unfold weight measure rawNorm factorAt markAt wideAt
  split_ifs <;> rfl

def normalized (n v : F) (h : Front.Card F) := if h.1.2.2 then n / v else 0

theorem normalized_eq (r : Shows z g) (w : InputOK R z.1) (i : Fin n) :
    let b := lookup (reselect z).1 (reselect z).2 i.val
    normalized (weight z i.val) (weight z b.1.1) b = (reselect z).1.2.2.2 i.val := by
  classical
  change _ = tab 0 z.1.1.1 (chosenNorm z (votes z)) i.val
  rw [tab_in _ _ (i.isLt.trans_eq w.length.symm)]
  dsimp only [normalized]
  rw [r.card_at w,weight_norm,weight_norm]
  dsimp only
  rw [chosenNorm]
  split
  next v =>
    have a := of_decide_eq_true v
    rw [ite_eq_left ((r.full i).mpr a),r.pin]
    simp only [Guide.point]
    rw [← r.rep_val w _ a]
    simp only [Shows.picked,a,↓reduceIte]
  next v =>
    exact (ite_eq_right (fun q => v (decide_eq_true ((r.full i).mp q)))).symm

end NR53.Reserve.Strand
