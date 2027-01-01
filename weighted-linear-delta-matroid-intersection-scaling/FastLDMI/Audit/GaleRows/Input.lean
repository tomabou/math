import FastLDMI.Audit.GaleRows.Contact

/-! Specialization to the page returned by the original preparatory pass. -/

namespace FastLDMI.Audit.GaleRows
open LDMI MM Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

open Scan.Machine
variable [DecidableEq K] {d : Axis V} {i j b : Scan.Data V K → V}
  {z : Scan.Data V K → K} {m l t w : ℕ}

theorem patch_contact (q : Code d K m i) (y : Code d K l j)
    (e : Code d K t b) (c : Code d K w z) (r : List V) (s : Finset V)
    (D : Scan.Data V K) (x : Page V K) :
    let u := (Gale.patch d r s D).result
    let a := (patch d r s D x).result
    (corrected ⟨a,[.load]⟩ q y e c u).Emits (u.B (i u) (j u) - z u * u.B (i u) (b u))
      (((Code.input d K (Scan.Data V K)).cell q y e c).time u) :=
  corrected_exact (Code.input d K (Scan.Data V K)) q y e c _ _ (patch_value d r s D x) rfl

end
end FastLDMI.Audit.GaleRows
