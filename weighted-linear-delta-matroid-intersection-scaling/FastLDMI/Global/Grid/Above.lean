import FastLDMI.Global.Grid.Below

/-! # Each source propagates its bound to the entire traversed tree -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Sweep
open Numeric Numeric.Entry Distance Arbor Pulse Spans
noncomputable section

variable {T W V : Type} [DecidableEq W] {B : Numeric.Tree T W}
    {e f u v w r x y : W} {s t : W → Bool}
    {l : List (W × W × W)} {d a b : W → ℕ}
    {D : MatrixD V W} {N : ℕ}

theorem drop (d : W → ℕ) (x y z : W) (k : ℕ) :
    (one d x y k).val z ≤ d z := by
  by_cases h : z = x
  · rw [h,at_row]; exact min_le_left ..
  rw [off_row _ _ _ _ h]

namespace Trail

theorem decrease (p : Trail B s l) (δ b : W → ℕ) (v : W) :
    (bothWays B δ l b).val v ≤ b v := by
  induction p generalizing b with
  | begin => exact le_rfl
  | more p g m n ih =>
    rw [bothWays_val]
    exact (drop _ _ _ _ _).trans ((ih _).trans (drop _ _ _ _ _))

theorem upper (p : Trail B s l) (δ b : W → ℕ) :
    ∀ i j, s i = true → s j = true →
    (bothWays B δ l b).val j ≤ b i + (B.shorten δ).metric i j := by
  induction p generalizing b with
  | @begin r x =>
    intro i j h k
    rw [of_decide_eq_true h,of_decide_eq_true k,Tree.metric_self,Nat.add_zero]
    exact le_rfl
  | @more s l e u v p g m n ih =>
    let C := B.shorten δ
    let q := (one b u v (C.len e)).val
    let z := (bothWays B δ l q).val
    have k : C.Link e u v := ⟨g.shape.shorten _,g.edge,g.ends⟩
    have t (i j : W) (h : Function.update s v true i = true) (a : s j = true) :
        z j ≤ b i + C.metric i j := by
      by_cases h₀ : i = v
      · rw [h₀,Distance.comm C v j,(p.shrink δ).across k n a m,Distance.comm C j u]
        have r := ih q u j m a
        have l : q u ≤ b v+C.len e := (at_row b u v _).le.trans (min_le_right ..)
        change z j ≤ q u + C.metric u j at r
        rw [add_comm (C.metric u j),← add_assoc]
        exact r.trans (Nat.add_le_add_right l _)
      rw [Function.update_of_ne h₀] at h
      exact (ih q i j h a).trans (Nat.add_le_add_right (drop _ _ _ _ _) _)
    intro i j h a
    rw [bothWays_val]
    change (one z v u (C.len e)).val j ≤ b i + C.metric i j
    by_cases l₀ : j = v
    · rw [l₀,at_row]
      by_cases p₀ : i = v
      · subst i
        have off : q v = b v := off_row _ _ _ _ g.diff.symm
        rw [Tree.metric_self,Nat.add_zero]
        have r : z v ≤ q v := by
          exact p.decrease δ q v
        exact le_trans (min_le_left ..) (r.trans off.le)
      have r := t i u h m
      rw [Function.update_of_ne p₀] at h
      rw [(p.shrink δ).across k n h m]
      rw [← add_assoc]
      exact (min_le_right ..).trans (Nat.add_le_add_right r _)
    rw [Function.update_of_ne l₀] at a
    exact (drop _ _ _ _ _).trans (t i j h a)

end Trail

end
end FastLDMI.Global.Sweep
