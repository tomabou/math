import GMP.Panels.DecodeQuiet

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

open Harmonic Matrix

variable {b₀ c₀ : Bit}


theorem outside_tip_reply (hi : h.family.keep k i) (kill : h.Killed C)
    (me : e ∈ t.dummy) :
    face t (h.exterior i C) e.1 =
      if e = (h.tip i,h.bud i) then C (h.bud i) else 0 := by
  by_cases located : e.1 ∈ h.members i
  · have eq : face t (h.exterior i C) e.1 = h.exterior i C e.2 := by
      rw [face,sum_eq_single e.2]
      · rw [show Pf.contact t e.1 e.2 = 1 from Pf.bit_one (h.walls.own _ me),one_mul]
      · intro x _ diff
        by_cases hit : Adj t.A e.1 x
        · have m : x ∈ h.members i := (h.walls.fence _ (h.frame.date.member hi.1) e me located _ hit).resolve_right diff
          rw [exterior,ite_eq_left m,mul_zero]
        exact mul_eq_zero_of_left (Physical.zero hit) _
      simp
    rw [eq,exterior]
    by_cases a : e = (h.tip i,h.bud i)
    · subst e
      simp [(h.split hi.1).2.2]
    rw [ite_eq_left ((h.paired hi.1 me a).mp located),ite_eq_right a]
  have notOwner : e ≠ (h.tip i,h.bud i) := fun r => located (r.symm ▸ (h.split hi.1).2.1)
  rw [ite_eq_right notOwner,← kill e me]
  apply sum_congr rfl
  intro x _
  by_cases hit : Adj t.A e.1 x
  · have m : x ∉ h.members i := fun mx =>
      located (h.guarded.closed _ me _ (h.frame.date.member hi.1) _ mx hit)
    rw [exterior,ite_eq_right m]
  simp [show Pf.contact t e.1 x = 0 from Physical.zero hit]

theorem exterior_killed (hi : h.family.keep k i) (kill : h.Killed C)
    (zero : C (h.bud i) = 0) : h.Killed (h.exterior i C) := by
  intro e me
  rw [h.outside_tip_reply hi kill me,zero,ite_self]

end GMP.Panels.FrozenChart
