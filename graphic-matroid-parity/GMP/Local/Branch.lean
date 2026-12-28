import GMP.Local.Child

/-!
# Evaluation at a side branch
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem child_factor (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Illuminated Q) (ok : h.Adjusted i Q (h.level z) y C)
    (mz : z ∈ h.members i) (off : z ∉ h.members j)
    (turn : h.turning i Q (h.level z) j) (read : h.Readable j Q x) :
    h.amount z (h.limitTo j C) = C x * h.gauge z (h.lifted j Q) := by
  obtain ⟨mj,_,eq,below⟩ := turn
  have w := (lit.lit _ ok.keep).witness
  have hj := (h.mem_children.mp mj).1
  have child := h.lower_legal w mj ok.high ok.legal (ok.low lit.lit)
  have before := h.earlier ok.keep mj
  have gt : h.day j < h.target j Q + h.level z := by omega
  obtain ⟨b,p⟩ := (lit.lit _ hj).seen
  have pivot := h.read_single lit.lit hj read (below.trans ok.high) gt child p
  rw [show h.limitTo j C x = C x from ite_eq_left (h.located read.seat)] at pivot
  change _ = C x * h.amount z (h.projected j Q)
  rw [h.amount_eq,h.amount_eq,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← mul_assoc,projected]
  by_cases level : h.level u = h.target j Q
  · have gt' : h.day j < h.level u + h.level z := by omega
    rw [ite_eq_left level,h.local_bound hj p child gt',pivot]
  rw [ite_eq_right level,mul_zero,zero_mul]
  by_cases nz : h.limitTo j C u = 0
  · rw [nz,zero_mul]
  obtain ⟨here,live⟩ := h.limit_support nz
  have le := ok.low lit.lit u live
  exact mul_eq_zero_of_right _ (h.external_zero run ok.keep mj mz off here (by omega))

def Stops (i : ℕ) (Q : UMP.Selection m) (z : Node n m) :=
  ∀ j ∈ h.children i, h.used Q j → z ∉ h.members j

theorem child_absent (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Illuminated Q) (ok : h.Adjusted i Q (h.level z) y C)
    (mz : z ∈ h.members i) (finish : h.Stops i Q z) (mj : j ∈ h.children i)
    (no : ¬ h.turning i Q (h.level z) j) : h.amount z (h.limitTo j C) = 0 := by
  by_cases active : h.used Q j
  · exact h.child_blank run lit ok mj mz (finish j mj active) no
  exact h.vacant_amount run z lit.lit ok mj active

end GMP.Panels.FrozenChart
