import FastLDMI.Arms.TJ.Cull.Forward

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable {x y u v a d c z : K} {e f g : Bool}

variable [DecidableEq K] {p : Plane K}

namespace Trail
variable {s t : Trail I K} {r₀ r₁ : Flags K} {w : Style K}

theorem open_begin (h : (beginAt w e U i p).Has x y) :
    Can (decide (i ∈ U)) (flip e x y) ∧ ∃ u, (w.act p).Has u (flip e y x) := by
  rw [←Plane.second_iff,←enter_iff,recover,recover]
  exact h

theorem extend_left (a : Allowed U ρ) (h : (beginAt w e U i p).Has x y)
    (s : Trail I K) (d : i ∉ s.reads) :
    ∃ η u v, Allowed U η ∧ p.Has u v ∧ stage s i w e η u v = s.run ρ x y := by
  obtain ⟨q,l,t⟩ := open_begin h
  let η := Function.update ρ i (flip e x y)
  refine ⟨η,_,_,override a q,Style.received t,?_⟩
  have g : η i = _ := Function.update_self _ _ _
  simp only [stage,(w.send l (flip e y x)).2,g,recover]
  exact congr (t:=s) (ρ:=η) (η:=ρ)
    (fun j u => Function.update_of_ne (show j ≠ i by rintro rfl;exact d u) ..) _ _

theorem extend_right (h : Sound U (beginAt w e U i p) s r₀)
    (a : Allowed U τ) (b : (nextAt w e p r₀).Has u v)
    (h₁ : i ∉ s.reads) (h₂ : i ∉ t.reads) (d : Disjoint s.reads t.reads) :
    let y := flip e r₀.right r₀.left * v
    let X := w.left u y
    let Y := w.right u y
    p.Has X Y ∧ ∃ ρ, Allowed U ρ ∧ true ∉ (stage s i w e ρ X Y).checks ∧
      (stage s i w e ρ X Y).root = v ∧ t.run ρ u v = t.run τ u v := by
  obtain ⟨k,g⟩ := Plane.reduction.mp b
  obtain ⟨q,ρ,b₀,j,r⟩ := h.fill _ g
  obtain ⟨s₁,_⟩ := open_begin q
  let y := flip e r₀.right r₀.left * v
  let x := flip e (r₀.left*v) (r₀.right*v)
  let η := Function.update (fuse s.reads ρ τ) i x
  have g₁ : η i = x := Function.update_self _ _ _
  have L : ∀ j ∈ s.reads, η j = ρ j := by
    intro j n;unfold η
    rw [Function.update_of_ne (show j ≠ i from by rintro rfl;exact h₁ n)]
    exact if_pos n
  have R : ∀ j ∈ t.reads, η j = τ j := by
    intro j n;unfold η
    rw [Function.update_of_ne (show j ≠ i from by rintro rfl;exact h₂ n)]
    exact if_neg (disjoint_left.mp d.symm n)
  have o : stage s i w e η (w.left u y) (w.right u y) =
      s.run ρ (r₀.left*v) (r₀.right*v) := by
    simp only [stage,(w.send u y).2,g₁,congr L]
    simp only [x,y,←flip_scale,recover]
  refine ⟨Style.received k,η,override (fuse_ok b₀ a s.reads) s₁,?_,?_,congr R u v⟩
  · exact (congrArg (fun z => true ∉ z.checks) o).mpr j
  exact (congrArg Out.root o).trans r

end Trail

end Cull

end
end FastLDMI.Arms.TJ
