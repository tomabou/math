import FastLDMI.Audit.GaleRows.Read
import FastLDMI.Gale.Patch

/-! Pass the initialized row and column flags to the first-contact scan. -/

namespace FastLDMI.Audit.GaleRows
open LDMI MM Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

open Arms.Dag

structure Input (V K : Type) where
  hub : V → V
  page : Page V K
  field : V → K

/-- Only a specification map. The concrete argument retains the page. -/
def expose (a : Input V K) : Scan.Data V K := ⟨a.hub,view a.page,a.field⟩

variable (d : Axis V) (r : List V) (s : Finset V) (D : Scan.Data V K) (x : Page V K)

def patch : Measured (Input V K) :=
  let u := build d r s D.B x
  let v := Gale.shade d s D.c
  ⟨⟨D.hub,u.value,v.val⟩,u.cost+v.time+
    steps [.read,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.write,
      .write,.write]⟩

theorem patch_value :
    expose (patch d r s D x).result = (Gale.patch d r s D).result := by
  simp only [patch,expose,build_view,Gale.patch]

theorem patch_time : (patch d r s D x).time = (Gale.patch d r s D).time := by
  simp only [patch,build_cost,Gale.patch]

theorem patch_read (i j : V) :
    read (patch d r s D x).result.page i j = Pulse.cell (Gale.patch d r s D).result.B i j := by
  rw [← patch_value d r s D x,read_eq]
  rfl

theorem patch_guard (i j : V) :
    (read (patch d r s D x).result.page i j).time = 7 ∧
    (i ∉ r → j ∉ r →
      (patch d r s D x).result.page.rows i j = x.rows i j ∧
      (lookup (patch d r s D x).result.page i j).events =
        [.fetch,.fetch,.arithmetic,.branch,.literal,.store]) := by
  refine ⟨by rw [patch_read,Pulse.cell_time],?_⟩
  intro a b
  refine ⟨untouched d r s D.B x a b,?_⟩
  exact congrArg Evaluation.events (miss x d r s D.B a b)

end
end FastLDMI.Audit.GaleRows
