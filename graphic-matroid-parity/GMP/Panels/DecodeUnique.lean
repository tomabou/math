import GMP.Panels.DecodeTrim
import GMP.Panels.PfRemainder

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


theorem null_unique (nz : h.weight i Q x ≠ 0) (sol : h.LocalNull i Q C)
    (zero : C x = 0) : C = 0 := by
  have mx := (Pf.exposed nz).1
  rw [weight,Pf.co,ite_eq_left mx] at nz
  have here : ∀ y, C y ≠ 0 → y ∈ (h.zone i Q).erase x := fun y hit =>
    mem_erase.mpr ⟨fun eq => hit (eq.symm ▸ zero),sol.inside _ hit⟩
  funext y
  by_contra hit
  obtain ⟨z,mz,ne,_⟩ := Pf.remainder (history_core _ h.ok).bi nz here hit
  exact ne (sol.quiet z (mem_of_mem_erase (mem_of_mem_erase mz)))

theorem null_choice (nz : h.weight i Q x ≠ 0) (sol : h.LocalNull i Q C)
    (ne : C ≠ 0) : C = h.weight i Q := by
  have cx : C x ≠ 0 := fun off => ne (h.null_unique nz sol off)
  have localDiff : h.LocalNull i Q (C - h.weight i Q) := by
    constructor
    · intro y nz
      by_contra out
      have m := not_not.mp (mt (sol.inside y) out)
      have q := not_not.mp (mt (h.weight_inside i Q y) out)
      exact nz (by simp [m,q])
    · intro y m
      simp only [face,Pi.sub_apply,mul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr ((sol.quiet y m).trans (h.null y m).symm)
  apply sub_eq_zero.mp
  exact h.null_unique nz localDiff (by rw [Pi.sub_apply,Pf.nonzero _ cx,Pf.nonzero _ nz,sub_self])

theorem beta_unique (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (nz : h.weight i Q x ≠ 0) (decoded : h.Decoded i Q C c₀) (ne : C ≠ 0) :
    C = h.beta i Q := by
  obtain ⟨E,lift⟩ := h.lift_kernel run hi decoded
  obtain ⟨eq,sol⟩ := h.raised_trim hi lift
  have hit : h.trim i E ≠ 0 := by
    intro no
    apply ne
    rw [← eq,no]
    funext y
    simp [majorPart]
  rw [← eq,h.null_choice nz sol hit]
  rfl

end GMP.Panels.FrozenChart
