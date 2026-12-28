import GMP.Panels.Decoder.TourValue

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}

namespace Schedule

variable (E : Schedule p (Q ∩ h.pairs i))


open Matrix

noncomputable def restrict (C : FrozenChart.SignalSpace n m) := fun j => C (E.node n j)

noncomputable def pad (v : Fin (2*p) → Bit) : FrozenChart.SignalSpace n m :=
  Function.extend (E.node n) v 0

theorem restrict_pad (v : Fin (2*p) → Bit) : E.restrict (E.pad v) = v :=
  funext fun j => (E.node_inj n).extend_apply v 0 j

theorem pad_within (v : Fin (2*p) → Bit) : h.Within i Q (E.pad v) := by
  intro x nz
  by_contra bad
  exact nz (Function.extend_apply' (f:=E.node n) v (0 : FrozenChart.SignalSpace n m) x (mt (E.covers h x).mpr bad))

variable {C : FrozenChart.SignalSpace n m}

theorem restrict_ne (live : h.Within i Q C) (ne : C ≠ 0) : E.restrict C ≠ 0 := by
  intro eq
  apply ne
  funext x
  by_contra off
  obtain ⟨j,rfl⟩ := (E.covers h x).mp (live x off)
  exact off (congrFun eq j)

theorem pad_ne {v : Fin (2*p) → Bit} (ne : v ≠ 0) : E.pad v ≠ 0 := by
  intro eq
  apply ne
  rw [← E.restrict_pad v,eq]
  rfl

theorem sum_of (live : h.Within i Q C) (g : FrozenChart.SignalSpace n m) :
    ∑ j, g (E.node n j) * E.restrict C j = g ⬝ᵥ C := by
  unfold restrict
  rw [E.sum h (fun x => g x * C x),dotProduct]
  apply sum_subset (subset_univ _)
  intro x _ bad
  exact mul_eq_zero_of_right _ (of_not_not (mt (live x) bad))

variable (showing : Tour.Realizes G (Refresh.onTree s h.roots) rot rank)
    (B : (E.stroke showing).Pins)

theorem entry (live : h.Within i Q C) (j : Fin (2*p)) :
    B.fragment.entry (E.restrict C) j = (h.K0 *ᵥ C) (E.node n j) := by
  simp only [Fragment.entry,E.coupling showing B]
  exact E.sum_of live (h.K0 (E.node n j))

theorem decoded (live : h.Within i Q C) {b : Bit} :
    h.Decoded i Q C b ↔
      B.fragment.Sol (E.restrict (h.edgeBit i)) b (E.restrict C) ∧
        Fragment.score (E.restrict (h.edgeBit i)) (E.restrict C) = 0 := by
  have last : Fragment.score (E.restrict (h.edgeBit i)) (E.restrict C) =
      h.edgeBit i ⬝ᵥ C := E.sum_of live _
  rw [last]
  constructor
  · intro dec
    exact ⟨fun j => (E.entry showing B live j).trans (dec.rows _ (E.member h j)),dec.last⟩
  rintro ⟨sol,orth⟩
  refine ⟨live,orth,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := (E.covers h x).mp hx
  exact (E.entry showing B live j).symm.trans (sol j)

end Schedule

end GMP.Panels.Decoder
