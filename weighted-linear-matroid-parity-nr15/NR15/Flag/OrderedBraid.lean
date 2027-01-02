import NR15.Flag.RatioBlock
import NR15.Flag.OrderedStripe

/-! A sequence of nonzero corrections on ordinary heavy arms of one
color. Consecutive entries either supply a usable transition ratio
or certify the loss of the old representative. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}


structure Braid (w : Sequence I F) (tip : J → I) (ord : J → ℕ)
    (pos : J → Fin w.length) where
  n : ℕ
  item : ℕ → J
  q : ℕ → I → F
  coeff : ℕ → F
  jump : Mem F
  present : ∀ i < n, Delivery w (pos (item i)) (tip (item i)) (q i) (coeff i)
  clear : ∀ i < n, ∀ j < n, q i (tip (item j)) = 0
  ordered : ∀ i j, i < j → j < n → ord (item i) < ord (item j)
  early : ∀ i, i+1 < n → pos (item i) < pos (item (i+1))
  ratio : ∀ i, i+1 < n → jump i ≠ 0 → q i - jump i • q (i+1) ∈ priorSpan w (pos (item (i+1)))
  reset : ∀ i, i+1 < n → jump i = 0 → ¬Leads (priorSpan w (pos (item (i+1)))) (q (i+1)) (q i)

namespace Braid
variable (c : Braid w tip ord pos)

def offset (i : ℕ) := Ratio.start c.jump i
def pointer (i : ℕ) := c.q (c.offset i)
def factor (i : ℕ) := c.coeff i / Ratio.factor c.jump i
def adjusted (i : ℕ) := Skew.axis F (tip (c.item i)) + c.factor i • c.pointer i
def stack := Ratio.index c.jump c.n

theorem correction (h : i < c.n) :
    c.pointer i - Ratio.factor c.jump i • c.q i ∈ priorSpan w (pos (c.item i)) := by
  induction i with
  | zero => simp [pointer,offset,Ratio.factor,Ratio.start]
  | succ i ih =>
    by_cases t : c.jump i = 0
    · simp [pointer,offset,Ratio.factor,Ratio.start,t]
    let P := priorSpan w (pos (c.item (i+1)))
    have g : c.pointer i - Ratio.factor c.jump i • c.q i ∈ P :=
      earlier_le (c.early i h).le (ih (by omega))
    have e := P.smul_mem (Ratio.factor c.jump i) (c.ratio i h t)
    have u := P.add_mem g e
    rw [smul_sub,smul_smul,sub_add_sub_cancel] at u
    simpa [pointer,offset,Ratio.start,Ratio.factor,t] using u

theorem replaces (h : i < c.n) :
    Leads (priorSpan w (pos (c.item i))) (c.pointer i) (c.q i) :=
  ⟨_,Ratio.invertible _ _,c.correction h⟩

theorem covers (h : i < c.n) :
    Delivery w (pos (c.item i)) (tip (c.item i)) (c.pointer i) (c.factor i) := by
  have u := c.present i h
  have v := Ratio.invertible c.jump i
  refine ⟨div_ne_zero u.nonzero v,c.clear _ ((Ratio.le _ _).trans_lt h) _ h,?_,?_⟩
  · exact mt ((c.replaces h).eq le_rfl).mp u.visible
  apply u.row.trans
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul,add_sub_add_left_eq_sub]
  have g := (priorSpan w (pos (c.item i))).neg_mem
    ((priorSpan w (pos (c.item i))).smul_mem (c.factor i) (c.correction h))
  rwa [smul_sub,smul_smul,factor,div_mul_cancel₀ _ v,neg_sub] at g

theorem source_price {price : J → ℤ} (h : ∀ i, mono s (emitted w i))
    (inputs : ∀ i < c.n, solid s (price (c.item i)) (c.q i)) (m : i < c.n) :
    price (c.item i) = price (c.item (c.offset i)) :=
  agrees h (inputs i m) (inputs _ ((Ratio.le _ _).trans_lt m))
    (c.present i m).visible (c.replaces m).flip

end Braid
end NR15.Flag.Ordered.TF
