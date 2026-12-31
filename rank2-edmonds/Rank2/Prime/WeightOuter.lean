import Rank2.Prime.WeightHalf

/-! Crossing equations in the half case split into two pairwise comparisons. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
namespace Weight
open scoped Classical
variable {v a b : Fin m} {r : Rule} {p : Fin m → Fin m}

namespace Panel

def alpha (W : Cells m K) (v i j : Fin m) := gap W i j / H W i v

def alpha' (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) (j k : Fin m) :=
  -slope W v (p k) k * (gap W j v / H W j k)

def beta (W : Cells m K) (v i j : Fin m) := (R W i j - P W v i) / H W i v

def beta' (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) (j k : Fin m) :=
  offset W v (p k) k - slope W v (p k) k * ((P W k j - P W v j) / H W j k)

variable (h : Panel W v p)
include h

theorem outer (e : Edge W i v) (f : Far W j v) (he : Eligible W i j k) :
    Valid .half W i j k ↔
      alpha W v i j = alpha' W v p j k ∧ beta W v i j = beta' W v p j k := by
  obtain ⟨hn,g,u⟩ := he
  obtain ⟨hi,hi'⟩ := h.labels e g
  rw [Valid,alpha,alpha',beta,beta',←hi,←hi',angle,bridge h.standard g u,
    h.lines.ext (h.standard.sym hn) f e,h.lines.col (h.standard.sym hn) f e,slope,offset]
  unfold Edge at *
  apply and_congr
  · field_simp
    constructor <;> intro h' <;> linear_combination h'
  field_simp
  constructor <;> intro h' <;> linear_combination -h'

end Panel

end Weight

end Rank2.Prime
