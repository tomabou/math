import NR15.Pursuit.Train

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pursuit

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}

namespace Train
variable (v : Train x S book d a a₀ i E k t)
include v

theorem drop (j : Fin n) :
    x.load a₀ j ≤ x.load a j := by
  induction v with
  | one _ _ w _ =>
    obtain ⟨r,h,c,m⟩ := w.slot.actual
    have z : x.scale.2.2 < Mouth.mass x.scale (Bank.area r) := by
      rw [← m];exact w.hot.high
    rw [w.state.cost h c z]
    exact Nat.le_add_right _ _
  | more _ _ w _ ih =>
    obtain ⟨r,h,c,m⟩ := w.slot.actual
    have z : x.scale.2.2 < Mouth.mass x.scale (Bank.area r) := by
      rw [← m]; exact w.hot.high
    rw [w.state.cost h c z]
    exact ih.trans (Nat.le_add_right _ _)

def rest (x : Source F n) (a : Bank.Old F n) :=
  ∑ j ∈ x.hit.toFinset, x.load a j

theorem charge : rest x a₀ + t ≤ rest x a := by
  obtain ⟨j,e,m⟩ := v.touches
  have l := Set.mem_toFinset.mpr m
  unfold rest
  rw [← Finset.add_sum_erase _ _ l,← Finset.add_sum_erase _ (x.load a) l,(v.depth e).1]
  have q := Finset.sum_le_sum (s:=x.hit.toFinset.erase j) (fun i _ => v.drop i)
  omega

theorem order (e : a₀.owner j = a₀.owner r) : a.owner j = a.owner r := by
  induction v with
  | one _ _ w _ => exact w.refine e
  | more _ _ w _ ih => exact w.refine (ih e)

theorem fixed (e : j ∉ cell a i) : a₀.owner j = a.owner j ∧ a₀.pile j = a.pile j := by
  induction v with
  | one _ _ w _ => exact ⟨(w.fixed e).1,(w.fixed e).2.1⟩
  | more h l w v ih =>
    have y := ih (fun t => e (close h l w v.first t))
    exact ⟨y.1.trans (w.fixed e).1,y.2.trans (w.fixed e).2.1⟩

theorem earlier (h : j ∉ cell a i) (l : Slope.Hot x.scale x.hit a₀ j) :
    Slope.Hot x.scale x.hit a j := by
  refine ⟨l.hit,?_,?_⟩
  · have u : a₀.owner j ∉ cell a i := by
      rw [(v.fixed h).1]
      change a.owner (a.owner j) ≠ a.owner i
      obtain ⟨_,w,_⟩ := v.live.forest
      rw [w.fixed]
      exact h
    have g := l.live
    rw [(v.fixed u).2,(v.fixed h).1] at g
    exact g
  exact l.high.trans_le (Mouth.monotone (show cell a₀ j ⊆ cell a j from fun _ e => v.order e))
end Train

end NR15.Pursuit
