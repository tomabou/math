import FastLDMI.Arms.TJ.Cull.Sound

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

def stage (s : Trail I K) (i : I) (w : Style K) (e : Bool) (ρ : I → K) (x y : K) :=
  let d := w.give x y
  s.run ρ (flip e (ρ i) d) (flip e d (ρ i))

theorem run_branch (s t : Trail I K) (i : I) (w : Style K) (e : Bool)
    (ρ : I → K) (x y : K) :
    (branch w e i s t).run ρ x y =
      let a := stage s i w e ρ x y
      let b := t.run ρ (w.hold x y) a.root
      ⟨a.checks ++ b.checks,b.root⟩ := rfl

theorem first_in (a : Allowed U ρ) (b : p.Has x y) :
    (beginAt w e U i p).Has (flip e (ρ i) (w.give x y)) (flip e (w.give x y) (ρ i)) :=
  enter_iff.mpr ⟨eligible a,Plane.second_iff.mpr ⟨_,Style.sent b w⟩⟩

theorem first_out (h : Sound U (beginAt w e U i p) s r₀)
    (a : Allowed U ρ) (b : p.Has x y)
    (d : true ∉ (stage s i w e ρ x y).checks) :
    let z := (stage s i w e ρ x y).root
    w.give x y = flip e r₀.right r₀.left * z ∧ (nextAt w e p r₀).Has (w.hold x y) z := by
  let z := (stage s i w e ρ x y).root
  obtain ⟨u,v,g⟩ := h.fail a (first_in a b) d
  have c : w.give x y = flip e r₀.right r₀.left * z := by
    rw [←flip_scale,show r₀.right*z = flip e (w.give x y) (ρ i) from v.symm,
      show r₀.left*z = flip e (ρ i) (w.give x y) from u.symm,recover]
  exact ⟨c,Plane.reduction.mpr ⟨by rw [←c];exact Style.sent b w,g⟩⟩

theorem both_out (h : Sound U (beginAt w e U i p) s r₀)
    (g : Sound U (nextAt w e p r₀) t r₁)
    (a : Allowed U ρ) (b : p.Has x y)
    (d : true ∉ ((branch w e i s t).run ρ x y).checks) :
    let z := ((branch w e i s t).run ρ x y).root
    x = (done w e r₀ r₁).left*z ∧ y = (done w e r₀ r₁).right*z ∧ Can r₁.free z := by
  rw [run_branch] at d ⊢
  dsimp only at d ⊢
  obtain ⟨d₀,d₁⟩ := inactive_append.mp d
  obtain ⟨v,m⟩ := first_out h a b d₀
  obtain ⟨q,k,l⟩ := g.fail a m d₁
  rw [k,←mul_assoc] at v
  refine ⟨?_,?_,l⟩
  · refine (w.back x y).1.symm.trans ?_
    conv_lhs => rw [q,v,(w.scale _ _ _).1]
    rfl
  refine (w.back x y).2.symm.trans ?_
  conv_lhs => rw [q,v,(w.scale _ _ _).2]
  rfl

end Trail

end Cull

end
end FastLDMI.Arms.TJ
