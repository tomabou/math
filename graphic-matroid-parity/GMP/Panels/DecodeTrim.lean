import GMP.Panels.DecodeLift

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


structure LocalNull (i : ℕ) (Q : UMP.Selection m) (E : SignalSpace n m) : Prop where
  inside : h.InsideSignal i Q E
  quiet : ∀ x ∈ h.zone i Q, face t E x = 0

theorem outside_of_raise (hi : h.family.keep k i) (lift : h.Raised i Q C E)
    (mx : x ∉ h.members i) : h.majorPart E x = 0 := by
  rw [lift.primary]
  by_contra nz
  exact mx (mem_inter.mp (h.cluster_mem hi (lift.within x nz)).1).1

theorem raised_trim (hi : h.family.keep k i) (lift : h.Raised i Q C E) :
    h.majorPart (h.trim i E) = C ∧ h.LocalNull i Q (h.trim i E) := by
  have dark : h.majorPart (h.exterior i E) = 0 := by
    funext y
    by_cases m : y ∈ h.members i
    · simp [majorPart,exterior,m]
    rw [Pi.zero_apply,← h.outside_of_raise hi lift m]
    simp [majorPart,exterior,m]
  refine ⟨?_,?_,?_⟩
  · rw [← lift.primary]
    funext y
    by_cases m : y ∈ h.members i
    · simp [majorPart,trim,m]
    rw [h.outside_of_raise hi lift m]
    simp [majorPart,trim,m]
  · intro y nz
    have my : y ∈ h.members i := not_not.mp (fun off => nz (ite_eq_right off))
    rw [trim,ite_eq_left my] at nz
    rcases lift.live _ nz with major|dummy
    · have a : C y ≠ 0 := by rw [← lift.primary,majorPart,ite_eq_left major]; exact nz
      exact (h.cluster_mem hi (lift.within _ a)).1
    exact (h.zone_dummy dummy).mpr my
  intro y m
  rw [h.trim_unchanged hi (mem_inter.mp m).1
    (h.exterior_dark hi lift.live lift.kill dark lift.boundary)]
  exact lift.quiet _ m

end GMP.Panels.FrozenChart
