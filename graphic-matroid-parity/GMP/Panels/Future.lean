import GMP.Panels.TrialOptions
import GMP.Panels.FutureGrade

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


/-- An extension, expressed at the frozen entrance rather than in
coordinates of the residual table. -/
structure Bag.Forecast {h : FrozenChart G s t k a} (B : h.Bag)
    (D : Finset (Fin n)) (Q : UMP.Selection m) : Prop where
  sub : D ⊆ h.roots
  retired : B.spent ⊆ D
  keep : B.proposal ⊆ Q
  reg : Shell.Reachable h.rootTable h.group h.last Q (h.lengths Q) D

namespace Forecast

variable {h} {B : h.Bag} (f : B.Forecast D Q)

include f

theorem terminal (J : h.Peak) (pos : 0 < h.lengths Q (.inl J)) :
    ∃ x, h.mass (h.projected J.val Q) (some x) ≠ 0 := by
  obtain ⟨v,hit⟩ := f.reg.used _ pos
  rw [h.ordinary_apply,last,h.projected_part] at hit
  by_contra! bad
  apply hit
  rw [h.clear_eq _ (fun _ e => h.ordinary_sealed _ _ _ e),Fintype.sum_option]
  simp [bad,symbol]

theorem span (g : h.Group) : h.lengths Q g ≤ h.limit g := by
  rcases g with J|p
  · by_cases pos : 0 < h.lengths Q (.inl J)
    · obtain ⟨_,nz⟩ := terminal f J pos
      exact h.scan_bound (h.support_readable J (by rw [target,h.peak_length]) nz)
    omega
  rw [h.loose_length,limit]
  split <;> omega

theorem cap (g : h.Group) : h.birth g + h.lengths Q g ≤ 2*k+1 := by
  refine (Nat.add_le_add_left (span f g) _).trans ?_
  rcases g with J|p
  · rw [h.peak_birth]
    exact h.depth_cap J
  rw [limit,h.direct_end]
  have := h.direct_total p
  have := h.real_positive p.val false
  omega

theorem levels (i : Slots (h.lengths Q)) : h.birth i.1 + i.2.val < 2*k+1 :=
  (Nat.add_lt_add_left i.2.isLt _).trans_le (cap f i.1)

end Forecast
end GMP.Panels.FrozenChart

