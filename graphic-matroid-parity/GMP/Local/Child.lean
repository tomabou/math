import GMP.Local.Rim

/-!
# The only occupied child that can contribute externally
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

theorem turn_at (lit : h.Illuminated Q) (ok : h.Adjusted i Q f y C)
    (mj : j ∈ h.children i) (used : h.used Q j) (nz : h.limitTo j C x ≠ 0)
    (eq : h.level x + f = h.day i) : h.turning i Q f j := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp mj
  have w := (lit.lit _ ok.keep).witness
  have le := w.target_mono hj sub.1 used
  have low := ok.low lit.lit
  have child := h.lower_legal w mj ok.high ok.legal low
  have before := h.earlier ok.keep mj
  obtain ⟨z,p⟩ := (lit.lit _ hj).seen
  have on := nz
  rw [h.local_bound hj p child (show h.day j < h.level x + f by omega)] at on
  obtain ⟨live,there⟩ := mul_ne_zero_iff.mp on
  have a := h.bound hj there
  have b := low _ (h.limit_support live).2
  rw [(h.projection p).1] at b
  refine ⟨mj,used,by omega,lt_of_le_of_ne le ?_⟩
  intro same
  have vac := (ok.next lit mj ⟨used,same⟩).low lit.lit _ nz
  omega

theorem vacant_amount (run : Change.Lineage G.matrix s t h.code) (z : Node n m)
    (lit : h.Lit Q) (ok : h.Adjusted i Q f y C) (mj : j ∈ h.children i)
    (empty : ¬ h.used Q j) : h.amount z (h.limitTo j C) = 0 := by
  have w := (lit _ ok.keep).witness
  have child := h.lower_legal w mj ok.high ok.legal (ok.low lit)
  rw [h.amount_major run z child.inside child.killed,
    h.limit_empty w mj empty ok.high ok.legal (ok.low lit),gauge,Matrix.mulVec_zero,dotProduct_zero]

theorem child_blank (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Illuminated Q) (ok : h.Adjusted i Q (h.level z) y C)
    (mj : j ∈ h.children i) (mz : z ∈ h.members i) (off : z ∉ h.members j)
    (stop : ¬ h.turning i Q (h.level z) j) : h.amount z (h.limitTo j C) = 0 := by
  by_cases used : h.used Q j
  · rw [h.amount_eq]
    apply sum_eq_zero
    intro x _
    by_cases nz : h.limitTo j C x = 0
    · rw [nz,zero_mul]
    obtain ⟨here,live⟩ := h.limit_support nz
    have low : h.level x + h.level z < h.day i :=
      lt_of_le_of_ne (ok.low lit.lit _ live) (fun eq => stop (h.turn_at lit ok mj used nz eq))
    exact mul_eq_zero_of_right _ (h.external_zero run ok.keep mj mz off here low)
  exact h.vacant_amount run _ lit.lit ok mj used

end GMP.Panels.FrozenChart
