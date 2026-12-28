import GMP.Panels.HarmonicChart

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


theorem concentrate (run : Change.Lineage G.matrix s t h.code) (live : h.Carrier C)
    (kill : h.Killed C) (v : Node n m) :
    h.coefficients C v = h.majorPart C v := by
  obtain ⟨f,ch⟩ := Charted.trace run
  have row (x : Node n m) : C x * glyph (h.code x) v =
      h.majorPart C x * atom x v +
        ∑ e ∈ t.dummy, Pf.contact t e.1 x * C x * atom (f e) v := by
    by_cases nz : C x = 0
    · simp [majorPart,nz]
    rw [h.coordinates ch (live x nz),mul_add,mul_sum]
    congr 1
    · unfold majorPart
      split <;> simp
    apply sum_congr rfl
    intro _ _
    ac_rfl
  rw [coefficients]
  simp only [row,sum_add_distrib]
  have off (e : Node n m × Node n m) (me : e ∈ t.dummy) :
      ∑ x, Pf.contact t e.1 x * C x * atom (f e) v = 0 := by
    rw [← sum_mul]
    exact mul_eq_zero_of_left (kill _ me) _
  rw [sum_comm (s := univ) (t := t.dummy),sum_eq_zero off,add_zero]
  simp [atom]

theorem wave_live (major : h.major x) (w : Harmonic.Wave t h.K0 x C) : h.Carrier C :=
  fun y nz => (w.pure y nz).imp_left (fun (e : y = x) => e.symm ▸ major)

theorem wave_part (major : h.major x) (w : Harmonic.Wave t h.K0 x C) :
    h.majorPart C = atom x := by
  funext y
  by_cases e : x = y
  · subst y
    simp [majorPart,major,atom,w.unit]
  rw [majorPart,atom,ite_eq_right e]
  split
  · next valid =>
    by_contra ne
    exact h.major_dummy ((w.pure y ne).resolve_left (Ne.symm e)) valid
  rfl

end GMP.Panels.FrozenChart
