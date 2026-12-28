import GMP.Panels.Decode
import GMP.Local.Bilinear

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


theorem tip_free_bud (me : e ∈ t.dummy) : ¬h.isTip e.2 := by
  rintro ⟨f,mf,r⟩
  have edge := h.walls.own _ me
  rw [r] at edge
  exact h.walls.separate _ me _ mf edge

theorem quiet_real (live : h.Carrier C) (kill : h.Killed C) (zero : h.majorPart C = 0)
    (nz : C x ≠ 0) : h.isTip x := by
  rcases live _ nz with m|⟨e,me,rfl|rfl⟩
  · have eq := congrFun zero x
    rw [majorPart,ite_eq_left m] at eq
    exact (nz eq).elim
  · exact ⟨_,me,rfl⟩
  exact (nz (h.quiet_bud live kill zero me)).elim

theorem beta_ne (hi : h.family.keep k i) (nz : h.weight i Q x ≠ 0)
    (free : ¬h.isTip x) : h.beta i Q ≠ 0 :=
  fun off => free (h.quiet_real (h.carrier_weight i Q) (h.kill_weight hi Q) off nz)

noncomputable def trim (i : ℕ) (C : SignalSpace n m) (x : Node n m) :=
  if x ∈ h.members i then C x else 0

noncomputable def exterior (i : ℕ) (C : SignalSpace n m) (x : Node n m) :=
  if x ∈ h.members i then 0 else C x

theorem trim_live (i : ℕ) (live : h.Carrier C) : h.Carrier (h.trim i C) := by
  intro x nz
  by_cases m : x ∈ h.members i
  · rw [trim,ite_eq_left m] at nz
    exact live _ nz
  exact (nz (ite_eq_right m)).elim

theorem exterior_live (i : ℕ) (live : h.Carrier C) : h.Carrier (h.exterior i C) := by
  intro x nz
  by_cases m : x ∈ h.members i
  · exact (nz (ite_eq_left m)).elim
  rw [exterior,ite_eq_right m] at nz
  exact live _ nz

end GMP.Panels.FrozenChart

