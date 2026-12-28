import GMP.Panels.DecodeDot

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


def TipSignal (C : SignalSpace n m) : Prop := ∀ x, C x ≠ 0 → h.isTip x

theorem tip_live (tips : h.TipSignal C) : h.Carrier C := by
  intro x nz
  obtain ⟨e,m,rfl⟩ := tips x nz
  exact .inr ⟨e,m,.inl rfl⟩

theorem tip_killed (tips : h.TipSignal C) : h.Killed C := by
  intro e me
  apply sum_eq_zero
  intro x _
  by_cases z : C x = 0
  · exact mul_eq_zero_of_right _ z
  obtain ⟨f,mf,rfl⟩ := tips x z
  exact mul_eq_zero_of_left (Physical.zero (h.walls.separate _ me _ mf)) _

theorem tips_trim (tips : h.TipSignal C) (i : ℕ) : h.TipSignal (h.trim i C) := by
  intro x nz
  apply tips
  intro off
  exact nz (by simp [trim,off])

theorem trim_unchanged (hi : h.family.keep k i) (mx : x ∈ h.members i)
    (dark : ∀ y, y ∉ h.members i → C y ≠ 0 → h.isTip y) :
    face t (h.trim i C) x = face t C x := by
  apply sum_congr rfl
  intro y _
  by_cases m : y ∈ h.members i
  · rw [trim,ite_eq_left m]
  rw [trim,ite_eq_right m,mul_zero]
  symm
  by_cases off : C y = 0
  · exact mul_eq_zero_of_right _ off
  obtain ⟨e,me,rfl⟩ := dark y m off
  exact mul_eq_zero_of_left (Physical.zero (fun hit =>
    m (h.guarded.closed _ me _ (h.frame.date.member hi.1) _ mx hit.symm))) _

theorem tips_diff (run : Change.Lineage G.matrix s t h.code) (live : h.Carrier C)
    (kill : h.Killed C) : h.TipSignal (C - h.extendMajor run C) :=
  fun _ => h.quiet_real (h.difference_live run live) (h.difference_killed run kill)
    (h.difference_major run C)

end GMP.Panels.FrozenChart

