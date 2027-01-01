import FastLDMI.Tier.Dues.Eligible

/-! # Bound the new residual support using the actual clipped rows -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Dues
open Surface Sectional Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}
  {w₀ : Reform.Archive K k m} {u₀ M₀ N₀ : ℕ} {C₀ B₀ S₀ T₀ ε : ℝ}
  {g₀ : MM.Kernels} {d₀ : MM.Bank}


theorem transferred (a : Replay.Run z r e R X D w₀ W) (α : Fin k) (i : V)
    (h : Rewrite.row e w₀ α i ≠ 0) :
    Rewrite.value z e D w₀ α (Rewrite.center e w₀ α) ≤ Rewrite.value z e D w₀ α i ∧
      Rewrite.value z e D w₀ α i ≤ Rewrite.value z e D w₀ α (Rewrite.center e w₀ α) +
        2*(F α).item.len := by
  simp only [Rewrite.value,Rewrite.center,Function.comp_apply,Equiv.apply_symm_apply,Replay.plan]
  change (w₀.plan.step α).norm (e i) ≠ 0 at h
  refine ⟨(a.correct.valid α).downward _ h,?_⟩
  rw [a.correct.row] at h
  exact trim_upper (z.step α).positive.le h

theorem new_support (a : Replay.Run z r e R X D w₀ W) (α : Fin k) (j : Fin m)
    (h : (-w₀.plan.rho α) j ≠ 0) :
    e.symm j ∈ (F α).item.scope ∧ Rewrite.row e w₀ α (e.symm j) ≠ 0 := by
  have p : w₀.plan.rho α j ≠ 0 := neg_ne_zero.mp h
  have u : (w₀.plan.step α).hub ≠ j := by
    intro b
    subst j
    exact p (a.correct.steps.zero _)
  have q : (w₀.plan.step α).norm j ≠ 0 := by
    change (w₀.plan.step α).rho j ≠ 0 at p
    rw [(a.correct.steps.valid α α.isLt).2.2.1] at p
    exact fun h => p ((row_away u (w₀.plan.step α).norm).trans h)
  exact ⟨by_contra fun x => q (a.correct.localRow z.ordered a.answers α x),
    by simpa [Rewrite.row] using q⟩

variable [DecidableEq K]

theorem replacement_width (a : Replay.Run z r e R X D w₀ W) (v : live t e D F α) :
    Rectangular.weight (-w₀.plan.rho α) ≤ Track.replacement z e D w₀ α := by
  apply width e v
  intro j y
  obtain ⟨u,p⟩ := new_support a α j y
  exact ⟨e.symm j,u,e.apply_symm_apply j,transferred a _ _ p⟩

end
end FastLDMI.Tier.Dues
