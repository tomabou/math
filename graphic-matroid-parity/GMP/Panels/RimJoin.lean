import GMP.Panels.RimScale
import GMP.Panels.KeyIdle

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


theorem pin_active (nz : B.pin J j x ≠ 0) :
    x ∈ h.activeSpace B.spent B.proposal := by
  obtain ⟨busy,_,rfl⟩ := B.pin_key nz
  have live : 0 < h.lengths B.proposal (.inl J) := (B.length_count _).symm ▸ busy
  exact h.scope_sub (v := .inr (.inl ⟨.inl J,live⟩)) (B.anchor_mem busy)

theorem load_active (run : Change.Lineage G.matrix s t h.code) (sol : B.Solves c₁ C)
    (nz : C x ≠ 0) (hit : B.load c₂ x ≠ 0) : x ∈ h.activeSpace B.spent B.proposal := by
  by_cases e : h.audible c₂ x = 0
  · rw [load,Pi.add_apply,e,zero_add] at hit
    rcases c₂ with _|⟨J|p,j,E⟩|_ <;> try exact (hit rfl).elim
    exact B.pin_active (J := J) (j := j) hit
  obtain ⟨y,_,p⟩ := exists_ne_zero_of_sum_ne_zero e
  exact B.reachable run sol nz (right_ne_zero_of_mul p)

theorem sum_leading (run : Change.Lineage G.matrix s t h.code) (sol : B.Solves c₁ C)
    (tie : h.age c₂ + h.age c₁ = 2*k+1) :
    ∑ x, C x * B.load c₂ x =
      ∑ v : B.Rim, B.scale C c₁ v * (∑ x, B.portRow v x * B.load c₂ x) := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm (s := (univ : Finset B.Rim))]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  by_cases off : B.load c₂ x = 0
  · simp [off]
  congr 1
  by_cases nz : C x ≠ 0
  · have a := B.load_level off
    have b := B.solution_level sol nz
    exact B.combined sol (by omega) (B.load_active run sol nz off)
  rw [not_not.mp nz]
  symm
  apply sum_eq_zero
  intro v _
  by_contra hit
  have mem := h.row_support (right_ne_zero_of_mul hit)
  have eq := (B.row_level (right_ne_zero_of_mul hit)).trans (B.scale_level (left_ne_zero_of_mul hit))
  exact nz (by rw [B.index_of (v := v) sol mem eq]; exact hit)


end Bag
end GMP.Panels.FrozenChart

