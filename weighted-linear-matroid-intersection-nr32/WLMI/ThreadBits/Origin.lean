import WLMI.ThreadBits.Visits
import WLMI.ThreadBits.Growing

/-! # Keeping the same height allowance at every depth of the solver -/
noncomputable section
namespace WLMI.ThreadBits
open History Height
variable {K : Type} [Field K] [DecidableEq K] {n r l k : ℕ}
  {O : Origin K l r} {C : Machine K}

structure Roots (C : Machine K) (O : Origin K l r) (k : ℕ) : Prop where
  pos : 2 ≤ k
  base : O.r ≤ k
  cols : O.N ≤ k
  rank : r ≤ 578*k
  width : l ≤ k
  loss : C.g.loss ≤ k
  left : Table C.g O.U k
  right : Table C.g O.V k
  letters : Letters C.g (Flag.letter O.s) k

abbrev heightAt (C : Machine K) (O : Origin K l r) (k : ℕ) :=
  inputBudget k k O.N O.r r C.g.loss

theorem Roots.wide (h : Roots C O k) {A : Skin.Pack K n r} (ha : O.wide A) :
    PackOK C.g k (heightAt C O k) A :=
  (ha.bound h.left h.right h.letters).2

theorem Roots.dense (h : Roots C O k) {A : Flag.Family K n} (ha : O.dense A) :
    DenseOK C.g k (heightAt C O k) A :=
  (ha.bound h.left h.right h.letters).2

theorem Roots.size (h : Roots C O k) :
    heightAt C O k ≤ inputBudget k k k k (578*k) k := by
  have hu := h.cols
  have hv := h.base
  have hw := h.rank
  have hh := h.loss
  unfold heightAt inputBudget inputPanel
  dsimp only
  gcongr

end WLMI.ThreadBits
