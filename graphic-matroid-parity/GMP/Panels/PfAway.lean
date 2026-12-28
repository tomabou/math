import GMP.Panels.PfExtract

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : Finset (V × V)} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open UMP.HI.Reverse UMP.Frozen

variable [Fintype V] {U W X : Finset V} {base : V → Bool}


theorem elsewhere (h : OnSupport t U M) (one : boundary X M = 1) (me : e ∈ M) (cr : Cross X e) :
    UMP.Frozen.exposed Xᶜ e ∈ U \ X ∧ HasCover t.A ((U \ X).erase (UMP.Frozen.exposed Xᶜ e)) := by
  have same (f : V × V) : Cross Xᶜ f ↔ Cross X f := by simp [Cross]; tauto
  have eq : boundary Xᶜ M = 1 := by
    rw [boundary,show M.filter (Cross Xᶜ) = M.filter (Cross X) from filter_congr (fun f _ => same f)]
    exact one
  have sets : Xᶜ ∩ U = U \ X := by ext; simp [and_comm]
  rw [← sets]
  exact extract h eq me ((same e).mpr cr)

theorem alternate (a : V → ℤ) :
    a (UMP.Frozen.exposed X e) + a (UMP.Frozen.exposed Xᶜ e) = a e.1 + a e.2 := by
  by_cases m : e.1 ∈ X <;> simp [UMP.Frozen.exposed,m,add_comm]

end GMP.Panels.Pf
