import Rank2.Prime.ChordSigns
import Rank2.Prime.Shadow

/-! A comparison table needs no upper-right entries from the input. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Chord
open scoped Classical
variable {m : ℕ} {K : Type} [Field K] {w : Fin m × Bool → ℕ}
    {E : Fin m → Fin m → Prop} {r d x v y : Fin m → K} {c : K}
    {i j k l : Fin m} {W : Cells m K}

theorem table_standard (hw : Naji.Word E w) (r d : Fin m → K) (hc : c ≠ 0) :
    Standard (table w r d c) := by
  let Z := table w r d c
  have hs := sound hw r d hc
  have he := standard (canonical m K) (hs (canonical m K) (expansion Z)).local_conditions
  have ht : clean Z = Z := by
    ext i j p q
    fin_cases p <;> fin_cases q <;> simp [delta,Z,diag,cell]
  rwa [expansion,ht] at he

structure Orientation (W : Cells m K) (w : Fin m × Bool → ℕ) (r : Fin m → K) (c : K) :
    Prop where
  word : Naji.Word (Edge W) w
  site : ∀ i, r i ≠ 0
  common : c ≠ 0
  off : ∀ ⦃i j⦄, Far W i j → gap W i j = r i * sign K (labels w i j)
  on : ∀ ⦃i j⦄, Edge W i j → H W i j = (r i * r j / c) * sign K (labels w i j)

namespace Orientation
variable (ho : Orientation W w r c)
include ho

theorem same_H (hw : Standard W) (d : Fin m → K) : H W = H (table w r d c) := by
  funext i j
  by_cases h : i = j
  · subst j
    rw [hw.diag,(table_standard ho.word r d ho.common).diag]
  by_cases e : Edge W i j
  · rw [ho.on e,edge_eq ho.word e]
  rw [far_eq ho.word h e]
  exact not_not.mp e

theorem same_gap (hw : Standard W) (d : Fin m → K) : gap W = gap (table w r d c) := by
  funext i j
  by_cases h : i = j
  · subst j
    rw [hw.gap_diag,(table_standard ho.word r d ho.common).gap_diag]
  by_cases e : Edge W i j
  · rw [hw.nogap e,edge_gap ho.word e]
  rw [far_gap ho.word h e,ho.off ⟨h,not_not.mp e⟩]

theorem shadow (hw : Standard W) (f u : Fin m → K)
    (hp : ∀ i j, i ≠ j → P W i j =
      r j * (digit K (labels w j i) - 1) + f j - H W i j * u i) : Shadow W := by
  let d := fun i => P W i i - f i
  have hs := table_standard ho.word r d ho.common
  have hh := ho.same_H hw d
  refine ⟨_,hs.changed f 0 u,(sound ho.word r d ho.common).changed ..,?_,hh,?_⟩
  · funext i j
    rw [turn_P,←hh]
    by_cases h : i = j
    · subst j
      rw [hw.diag,zero_mul,sub_zero,P,P,diag]
      change P W i i = (P W i i - f i) + f i
      rw [sub_add_cancel]
    exact (hp i j h).trans (by rw [p_eq ho.word h])
  · rw [hs.turn_gap,ho.same_gap hw]

end Orientation

end Chord

end Rank2.Prime
