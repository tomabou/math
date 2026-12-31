import NR53.RestitchKeep
import NR53.ReplayWrite
import NR53.RefillUntil

/-! Read the normalized row from the same occurrence that directs the physical update. The equality test restricts it to the current price. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Wedge.Replay Skew.Hubs
variable {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U}
  {R : Hubs D H} {S : Set H} {M : Finset (Fin n)} {π q s : Fin n → ℤ}
  {X : Set (Fin n)} {v : Fin n → F} {A : Form F (Fin n → F)}
  {Q : H → Tagged F (Fin n) (Fin p)} {a : Fin n → Fin p → Prop} {t : ℤ}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  (l : x.width = n)

theorem paint_eq (n r : ℕ) : side (small n r) = rowBits n r := by
  funext i
  simp [side,small,rowBits]

theorem painted (i : Fin n) (r : ℕ) : tones n r i = sign (side (small n r) i) := by
  rw [paint_eq]
  rfl

theorem prices_odd (i : Fin n) (r : ℕ) : tones n r i % 2 = 1 := by
  rw [painted,sign]
  split <;> decide

theorem large (z : Step F) (j : ℕ) : wideAt z.bind.2.2.1 j = true := rfl

include l
theorem eval (p : ℕ) (tip : Mem ℕ) (o : ℕ) :
    evalAt n (event x p tip o).bind.2.2.2.1 = x.price n o := by
  funext i
  exact (tab_in (0:ℤ) (event x p tip o).value (i.isLt.trans_eq l.symm)).trans (value l p tip o i)

theorem normalized (p : ℕ) (tip : Mem ℕ) (e : (Refill.tag x n).Known o X π q s t j v B)
    (h : v j = 1) (c : ∀ i ∈ X, x.price n o i = q i) (d : j ∈ X) (u : i ∈ X) :
    rawNorm (event x p tip o).entry i.val = Spin.atPrice q j v i := by
  let z := event x p tip o
  have b : z.pin = j.val := e.pin
  have val (k : Fin n) (m : k ∈ X) : z.row k.val = Spin.atPrice q j v k := by
    have w : x.vectors o k.val = v k :=
      (rectangle_in x.vectors e.valid k.isLt).symm.trans (congrFun e.row k)
    have g : k.val < z.len := k.isLt.trans_eq l.symm
    rw [Step.row,tab_in _ _ g,b,value l,value l,c j d,c k m]
    change (if q j = q k then x.vectors o k.val else 0) = _
    rw [w];rfl
  change (if i.val = z.pin then 1 else if true = true then
    if i.val = z.pin then 0 else z.row i.val / z.row z.pin else 0) = _
  rw [b,val i u,val j d]
  by_cases h₀ : i = j
  · subst i
    simp [Spin.atPrice,h]
  simp [Spin.atPrice,h,show i.val ≠ j.val from mt Fin.ext h₀]

theorem matches_view (p : ℕ) (tip : Mem ℕ) (le : x.rows ≤ n)
    (e : (Refill.tag x n).Known o (domain R S) π q s t j v B) (d : R.ofAxis j ∈ S)
    (head : ∀ i, R.ofAxis i ∈ S → (x.cell i.val o).1 = (R.hub (R.ofAxis i)).val)
    (base : ∀ i, R.ofAxis i ∉ S → x.root i.val = (R.hub (R.ofAxis i)).val) :
    let b := (event x p tip o).bind
    Survey.Matches b.1 R S j (side (small n x.rows)) (fun k => (b.slot (R.hub k).val).head.1) := by
  let z := event x p tip o
  have valid (i : Fin n) : i.val < z.len := i.isLt.trans_eq l.symm
  have y (i : Fin n) : z.yes i.val = true ↔ R.ofAxis i ∈ S := e.area i
  refine ⟨rfl,l,le,?_,?_,fun i => by simp [side,small,Step.bind,Survey.m,Survey.counts,Step.layout,event],?_⟩
  · intro i
    change tab 0 z.len (fun k => if z.yes k then (z.2.1 k).1 else x.root k) i.val = _
    rw [tab_in _ _ (valid i)]
    by_cases a : R.ofAxis i ∈ S
    · rw [ite_eq_left ((y i).mpr a)]
      exact (congrArg Prod.fst (cell l p tip o i)).trans (head i a)
    rw [ite_eq_right (mt (y i).mp a)]
    exact base i a
  · intro i
    change tab 0 z.len (fun k => if z.yes k then z.pin else k) i.val = j.val ↔ _
    have g : z.pin = j.val := e.pin
    rw [tab_in _ _ (valid i),g]
    split
    next b => exact iff_of_true rfl ((y i).mp b)
    next b =>
      have a := mt (y i).mpr b
      exact iff_of_false (fun u => a ((Fin.ext u : i = j).symm ▸ d)) a
  intro k _
  change tab false z.len (fun i => (z.slot i).head.1) (R.hub k).val =
    (tab vacantSlot z.len z.slot (R.hub k).val).head.1
  rw [tab_in _ _ (valid _),tab_in _ _ (valid _)]

end NR53.Branched.Restitch
