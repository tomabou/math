import Rank2.Complete.Support

/-! A lexicographically first maximum-rank mask can use more variables
than another maximum-rank mask, over every field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Pencil.SupportExample
open MvPolynomial
variable (K : Type) [Field K]

/-- The affine pencil diag(X₀+X₁, X₀+X₂). -/
def data : Data 2 2 3 K :=
  (fun _ _ => 0, fun _ i j => if i = j then 1 else 0,
    fun k i j => if i = j ∧ (k = 0 ∨ k = i.succ) then 1 else 0)

def chosen : Support 3 := ![false,true,true]
def smaller : Support 3 := ![true,false,false]

def term (s : Support 3) (i : Fin 3) : Pol 3 K := if s i then X i else 0

theorem diagonal (s : Support 3) :
    symbolic (data K) s = !![term K s 0 + term K s 1, 0; 0, term K s 0 + term K s 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symbolic,data,entry,Fin.sum_univ_succ,term]

theorem determinant (s : Support 3) :
    (symbolic (data K) s).det =
      (term K s 0 + term K s 1) * (term K s 0 + term K s 2) := by
  simp [diagonal, Matrix.det_fin_two]

theorem full (s : Support 3) :
    rank (data K) s = 2 ↔ (symbolic (data K) s).det ≠ 0 := by
  let g := algebraMap (Pol 3 K) (FractionRing (Pol 3 K))
  change (g.mapMatrix (symbolic (data K) s)).rank = 2 ↔ _
  rw [full_iff_det, ← g.map_det]
  exact map_ne_zero_iff g (IsFractionRing.injective _ _)

theorem both : rank (data K) chosen = 2 ∧ rank (data K) smaller = 2 := by
  simp [full,determinant,term,chosen,smaller,X_ne_zero]

theorem chosen_first : First (data K) chosen := by
  have h : rank (data K) (Support.all 3) = 2 :=
    le_antisymm ((Matrix.rank_le_card_height _).trans (by simp))
      ((both K).1.ge.trans (rank_mono _ (Support.le_all _)))
  refine ⟨(both K).1.trans h.symm, fun i hi => ?_⟩
  apply lt_of_le_of_ne (rank_mono _ (Support.le_all _))
  rw [h, ne_eq, full, determinant, ne_eq, not_not]
  fin_cases i <;> simp [term,Support.front,chosen] at hi ⊢

theorem returned {s : Support 3} (h : First (data K) s) :
    s = chosen ∧ rank (data K) s = 2 ∧ rank (data K) smaller = 2 ∧
    (Finset.univ.filter (fun i => smaller i = true)).card <
      (Finset.univ.filter (fun i => s i = true)).card := by
  rw [h.unique (chosen_first K)]
  exact ⟨rfl,(both K).1,(both K).2,by decide⟩

end Rank2.Pencil.SupportExample
