import GMP.Panels.Sheet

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

open UMP.Shell.Chain

namespace Sheet

variable {h} {I R I' R' : Type} [Fintype I] [Fintype I'] {p : h.Sheet I R} {q : h.Sheet I' R'}

noncomputable def height (p : h.Sheet I R) (g : h.Group) :=
  Finset.univ.sup fun i => if (p.slot i).group = g then (p.slot i).step else 0

theorem height_at (p : h.Sheet I R) (i : I) :
    (p.slot i).step ≤ p.height (p.slot i).group := by
  suffices (if (p.slot i).group = (p.slot i).group then (p.slot i).step else 0) ≤
      p.height (p.slot i).group from (ite_eq_left rfl).symm.trans_le this
  exact le_sup (f := fun j => if (p.slot j).group = (p.slot i).group then (p.slot j).step else 0)
    (mem_univ i)

theorem height_le (p : h.Sheet I R) {g : h.Group}
    (bound : ∀ i, (p.slot i).group = g → (p.slot i).step ≤ j) : p.height g ≤ j := by
  apply Finset.sup_le
  intro i _
  split
  · exact bound i ‹_›
  exact Nat.zero_le _

theorem Covers.height (f : p.Covers q) (g : h.Group) : p.height g ≤ q.height g := by
  apply p.height_le
  rintro i rfl
  obtain ⟨j,e⟩ := f.1 i
  rw [←e]
  exact q.height_at _

theorem tallest (p : h.Sheet I R) {g : h.Group} (active : 0 < p.height g) :
    ∃ i, (p.slot i).group = g ∧ (p.slot i).step = p.height g := by
  by_contra! bad
  have low : p.height g ≤ p.height g - 1 := by
    apply p.height_le
    intro i same
    have bound := p.height_at i
    rw [same] at bound
    have err := bad i same
    omega
  omega

theorem height_present (p : h.Sheet I R) {g : h.Group} (active : 0 < p.height g) :
    h.present g (p.height g) := by
  obtain ⟨i,rfl,e⟩ := p.tallest active
  rw [←e]
  exact (p.slot i).live

end Sheet
end GMP.Panels.FrozenChart

