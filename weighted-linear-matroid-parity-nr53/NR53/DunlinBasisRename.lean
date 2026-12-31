import NR53.DunlinBasisRow
import NR53.RestartEmbed
import NR53.CropAxes

/-! Restrict to a compact set of coordinates after removing singletons. No equation about a discarded input is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Module Skew Wedge Wedge.Spin Wedge.Spin.Deferred
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n m : ℕ}
  {S T T' : Selection r} {J K V Y : Selection p} {a : Layout p S n}
  {A : Mat F r p} {H : Form F (Fin n → F)}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {X Z : List (Fin n)} {i : Fin n}
  {τ : Reprice.Task (Ordinary.Name p S) m} {e : Fin m ↪ Fin n}

open Spin.Crop

theorem term_mapped (F : Type) [Field F] (e : Fin m ↪ Fin n) (l : List (Fin m)) :
    push (incl F e) (term F l) = term F (l.map e) := by
  induction l with
  | nil => exact map_one _
  | cons i l ih =>
    change push (incl F e) (gen F (axis F i) * term F l) =
      gen F (axis F (e i)) * term F (l.map e)
    rw [map_mul,push_gen,incl_axis,ih]

theorem Represents.rename (b : Represents A J S a u) (y : Restart.Maps τ a e)
    {w : Ext F (Fin m → F) →ₗ[F] F}
    (eq : ∀ z, u (push (incl F e) z) ≠ 0 ↔ w z ≠ 0) :
    Represents A J S (layout τ) w := by
  intro V T sub X h m
  rw [← eq,term_mapped]
  apply b V T sub _ (h.map e.injective)
  rw [← y.domains,← m]
  ext i
  simp only [Set.mem_ofPred_eq,List.mem_map,Set.mem_range,Subtype.exists,exists_prop]

end NR53.Branched
