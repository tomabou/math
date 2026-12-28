import GMP.Panels.RimSignal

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

namespace Bag

variable {h} (B : h.Bag)

variable {v w : B.Rim}


theorem test_region (nz : B.testRow v x ≠ 0) : x ∈ B.region v := by
  rcases v with u|⟨J|p,g⟩|z
  · exact h.row_support (v := .inl u) nz
  · exact (Pf.exposed nz).1
  · exact h.row_support (v := .inr (.inl ⟨.inr p,g⟩)) nz
  · exact h.row_support (v := .inr (.inr z)) nz

theorem test_bound (nz : B.testRow v x ≠ 0) : h.level x ≤ B.gauge v := by
  rcases v with u|⟨J|p,g⟩|z
  · exact (B.row_level (v := .inl u) nz).le
  · rw [B.rim_busy,B.height_target]
    exact h.bound (h.peak J).1 nz
  · exact (B.row_level (v := .inr (.inl ⟨.inr p,g⟩)) nz).le
  · exact (B.row_level (v := .inr (.inr z)) nz).le

theorem test_leading (eq : h.level x = B.gauge v) : B.testRow v x = B.portRow v x := by
  rcases v with u|⟨J|p,g⟩|z <;> try rfl
  rw [B.rim_busy,B.height_target] at eq
  change h.weight _ _ _ = h.projected _ _ _
  rw [projected,ite_eq_left eq]

theorem test_here (v : B.Rim) : B.Here (B.testRow v) :=
  fun _ nz => B.room (B.test_region nz)

theorem port_here (v : B.Rim) : B.Here (B.portRow v) :=
  fun _ nz => B.room (v := v) (h.row_support nz)


end Bag
end GMP.Panels.FrozenChart

