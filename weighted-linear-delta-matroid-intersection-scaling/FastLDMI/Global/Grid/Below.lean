import FastLDMI.Global.Grid.Relax

/-! # Both sweeps preserve every feasible lower envelope -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Sweep
open Numeric Numeric.Entry Distance Arbor Pulse Spans
noncomputable section

variable {T W V : Type} [DecidableEq W] {B : Numeric.Tree T W}
    {e f u v w r x y : W} {s t : W → Bool}
    {l : List (W × W × W)} {d a b : W → ℕ}
    {D : MatrixD V W} {N : ℕ}

namespace Trail

theorem shrink (p : Trail B s l) (d : W → ℕ) : Trail (B.shorten d) s l := by
  induction p with
  | begin v => exact .begin v
  | more p g a b ih => exact .more ih ⟨g.shape.shorten _,g.edge,g.ends⟩ a b

theorem floor_one (g : B.Link e x y) (h : Distance.Label B a)
    (r : ∀ i ∈ B.verts, a i ≤ b i) :
    ∀ i ∈ B.verts, a i ≤ (one b x y (B.len e)).val i := by
  intro i u
  by_cases t : i = x
  · subst i
    rw [at_row]
    have p : B.metric y x = B.len e := by
      rw [extend_metric g.rev y,if_pos g.rev.separates,Tree.metric_self,zero_add]
    have l := h.upper g.first g.rev.first
    rw [p] at l
    exact le_min (r _ u) (l.trans (Nat.add_le_add_right (r _ g.rev.first) _))
  rw [off_row _ _ _ _ t]
  exact r _ u

theorem floor (p : Trail B s l) {δ : W → ℕ} (h : Distance.Label (B.shorten δ) a)
    (r : ∀ i ∈ B.verts, a i ≤ b i) :
    ∀ i ∈ B.verts, a i ≤ (bothWays B δ l b).val i := by
  induction p generalizing b with
  | begin => exact r
  | @more s l e u v p g m n ih =>
    have k : (B.shorten δ).Link e u v := ⟨g.shape.shorten _,g.edge,g.ends⟩
    rw [bothWays_val]
    let b₁ := (one b u v ((B.shorten δ).len e)).val
    have x := floor_one (b:=b) k h r
    have y := ih (b:=b₁) x
    have f := floor_one (b:=(bothWays B δ l b₁).val) k.rev h y
    intro i j
    exact f i j

end Trail

end
end FastLDMI.Global.Sweep
