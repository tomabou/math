import GMP.Panels.KeyGrade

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


noncomputable def interiorPart (J : h.Peak) (C : SignalSpace n m) (x : Node n m) :=
  if x ∈ h.zone J.val B.proposal then C x else 0

noncomputable def defect (J : h.Peak) (busy : 0 < B.count (.inl J))
    (C : SignalSpace n m) (x : Node n m) :=
  B.interiorPart J C x - C (B.anchor J busy) * h.weight J.val B.proposal x

theorem defect_here (busy : 0 < B.count (.inl J)) (C : SignalSpace n m) :
    ∀ x, B.defect J busy C x ≠ 0 → x ∈ B.pocket J busy := by
  intro x nz
  rw [pocket,mem_erase]
  constructor
  · rintro rfl
    exact nz (by simp [defect,interiorPart,B.anchor_mem busy,B.anchor_one busy])
  by_contra off
  have zero : h.weight J.val B.proposal x = 0 := by
    by_contra bad
    exact off (Pf.exposed bad).1
  exact nz (by simp [defect,interiorPart,off,zero])

theorem defect_image (busy : 0 < B.count (.inl J)) (C : SignalSpace n m)
    (mx : x ∈ h.zone J.val B.proposal) :
    Harmonic.face t (B.defect J busy C) x = Harmonic.face t (B.interiorPart J C) x := by
  have null : ∑ y, Pf.contact t x y * h.weight J.val B.proposal y = 0 := h.null x mx
  have eq (y) : Pf.contact t x y * (C (B.anchor J busy) * h.weight J.val B.proposal y) =
      C (B.anchor J busy) * (Pf.contact t x y * h.weight J.val B.proposal y) := by ac_rfl
  simp only [Harmonic.face,defect,mul_sub,sum_sub_distrib,eq]
  rw [← mul_sum,null,mul_zero,sub_zero]


end Bag
end GMP.Panels.FrozenChart

