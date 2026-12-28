import GMP.Panels.PortTimes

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

open Face.Stair Sum
open scoped Classical

variable {v w : h.Port Q D} {p : h.Loose} {J : h.Peak}

abbrev Argument := Node n m → Bit

noncomputable def point (Q : UMP.Selection m) (D : Finset (Fin n)) :
    h.Port Q D → Coord h.Group (Argument (n := n) (m := m)) n :=
  site h.last h.group (h.lengths Q) D Q ∘ Dormant.port (h.lengths Q) D

theorem row_argument (v : h.Port Q D) : h.columns Q D v =
    Layout.argument h.ports.bud h.ports.src (h.point Q D v) := by
  rcases v with u|⟨J|p,g⟩|z
  · rfl
  · exact (h.projected_part J Q).symm
  · rfl
  · rfl

theorem first_allowed (u : h.Group) : h.ports.allowed (inl u) (h.first u) := by
  change h.level (h.first u) = 2*k+1 - h.birth u ∧ h.side (h.first u) = 1 - h.tipColor u
  rw [birth,tipColor]
  have := h.first_range u
  have := h.side_le (h.first u)
  omega

theorem last_allowed {u : h.Group} (g : 0 < h.lengths Q u)
    (nz : h.last u Q x ≠ 0) (z : Argument (n := n) (m := m)) :
    h.ports.allowed (inr (inl (u,h.lengths Q u - 1,z))) x := by
  change h.level x = h.birth u + (h.lengths Q u-1) + 1 ∧
    h.side x = if (h.lengths Q u-1)%2 = h.tipColor u then 1 else 0
  cases u with
  | inl J =>
    have ne : h.projected J.val Q x ≠ 0 := nz
    refine ⟨?_,h.peak_side J g ne⟩
    rw [(h.projection ne).1,target,h.peak_birth,h.peak_length]
    rw [h.peak_length] at g
    omega
  | inr p =>
    obtain rfl : Sum.inl (p.val,true) = x := by simpa [last,atom] using nz
    have mp := (h.loose_used p).mp g
    have len : h.lengths Q (.inr p) = 1 := by rw [h.loose_length,ite_eq_left mp]
    rw [len,birth,tipColor,first]
    have side : h.side (inl (p.val,true)) = h.side (inl (p.val,false)) := rfl
    rw [side]
    have := h.side_le (inl (p.val,false))
    have := h.direct_total p
    have := h.real_positive p.val true
    split <;> omega

theorem row_allowed (sub : D ⊆ h.roots) (v : h.Port Q D) (x : Node n m)
    (nz : h.columns Q D v x ≠ 0) : h.ports.allowed (h.point Q D v) x := by
  rcases v with ⟨u,g⟩|⟨u,g⟩|z
  · obtain rfl : h.first u = x := by simpa [columns,row,atom] using nz
    exact h.first_allowed u
  · exact h.last_allowed g nz (h.last u (part h.group Q u))
  · obtain rfl : unitRow _ _ z.val = x := by simpa [columns,row,atom] using nz
    exact ⟨h.source_level (sub z.property),rfl⟩

end GMP.Panels.FrozenChart
