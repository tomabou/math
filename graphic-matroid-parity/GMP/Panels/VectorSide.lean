import GMP.Panels.VectorAge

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


theorem K0_side (nz : h.K0 x y ≠ 0) :
    (config G.matrix s).base x ≠ (config G.matrix s).base y := by
  let b := GMP.Search.Ordered.Input.initial G.matrix s
  have local_ok : (config G.matrix s).Local b := (initialized G.matrix s (2*m+n)).1
  have edge : Adj b.A x y := by
    by_contra no
    exact nz (Physical.zero no)
  exact local_ok.bi.flip edge

theorem signal_side (nz : ∑ i, h.stencil c₁ i * h.K0 i x ≠ 0) :
    (config G.matrix s).base x ≠ h.polarity c₁ := by
  obtain ⟨i,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact fun eq => h.K0_side (right_ne_zero_of_mul hit)
    ((h.stencil_side (left_ne_zero_of_mul hit)).trans eq.symm)

theorem scan_color (sc : h.scanned J j x) (pos : 0 < j) :
    h.side x = if (j-1)%2 = h.tipColor (.inl J) then 1 else 0 := by
  have read := (h.visible_iff.mp (h.source_weight sc)).1
  have eq : h.lengths (h.active J.val x) (.inl J) = j := by
    rw [h.peak_length]
    have e := h.level_of_scan sc
    rw [target,sc.2.2] at e
    omega
  have col := h.peak_side J (eq.symm ▸ pos) read
  rw [eq] at col
  exact col

theorem hit_polarity (sc : h.scanned J j x) (pos : 0 < j) (C : SignalSpace n m) :
    (config G.matrix s).base x ≠ h.polarity (.some (.inl (.inl J,j,C))) := by
  have prev := h.scan_color sc pos
  rw [side] at prev
  rw [polarity,Layout.color]
  have cap : h.tipColor (.inl J) ≤ 1 := Nat.sub_le _ _
  intro same
  dsimp only at same
  rw [same] at prev
  split_ifs at prev <;> simp at prev <;> omega

end GMP.Panels.FrozenChart

