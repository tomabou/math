import FastLDMI.Tier.Replay.Boundary
import FastLDMI.Tier.Sectional.Subchange

/-! # Each positive branch has a filtered transport at its own dimension -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Replay
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional Route
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}

variable {z : Locus policy F}

variable {U : Type} [Fintype U] [DecidableEq U] {a₀ : U → Fin m} {h₀ h₁ : U}


namespace Run
variable (h : Run z r e B X D v R)
include h

theorem component_path (c : Span (inside e F α) a₀)
    (b : a₀ h₀ = e (F α).item.hub) (d : a₀ h₁ = (v.plan.step α).hub) :
    Along (plan z e D v α ∘ a₀) h₁ (oldPrice e F α ∘ a₀) h₀ (F α).item.len
      (block a₀ (stageMap z e D v (α.val+1) α.isLt)) := by
  have t := Sectional.block_along c (part_split ..) d b (h.local_path α)
  have x : localPrice z e D v α ∘ a₀ = plan z e D v α ∘ a₀ := by
    ext i
    exact extend_eq (c.mem i) _ _
  rwa [Sectional.block_part c,x] at t

theorem component_map (c : Span (inside e F α) a₀)
    (d : a₀ h₁ = (v.plan.step α).hub) :
    block a₀ (stageMap z e D v (α.val+1) α.isLt) * block a₀ (motion e (F α)) =
      fuse h₁ ((v.plan.step α).norm ∘ a₀) ((feeAt z e v α).submatrix a₀ a₀) *
      block a₀ (stageMap z e D v α.val α.isLt.le) := by
  have y := congrArg (block a₀) (h.intertwines α)
  have p := (h.stage_grouped α.isLt).split (scope_fixed z e α)
  have t := confined_split (h.local_fan α)
  change Split _ _ (fan (v.plan.step α).hub (v.plan.step α).norm) at t
  have f := (split_basis t).mul (split_slide (supported_split (fee_support z e v α)))
  change Split _ _ (fuse (v.plan.step α).hub (v.plan.step α).norm (feeAt z e v α)) at f
  rw [Sectional.block_mul c p,Sectional.block_mul c f,
    sub_fuse c d t (h.correct.valid α).unit] at y
  exact y

theorem on_group (d : t ≤ k) (u : Closed (z.group e t) C) (c : Span C a₀) :
    Preserves (plan z e D v t ∘ a₀) (z.prices e t ∘ a₀)
      (block a₀ (stageMap z e D v t d)) :=
  Sectional.block_preserves c ((h.stage_grouped d).split u) (h.restored d)

theorem on_leaf (u : Closed (z.group e 0) C) (c : Span C a₀)
    (p : ∀ i j, C i → C j → z.group e 0 i = z.group e 0 j) :
    block a₀ (stageMap z e D v 0 (Nat.zero_le _)) =
      slide ((-v.matrix).submatrix a₀ a₀) * turn K (Sectional.pull a₀ D) *
        slide ((-z.stored e).submatrix a₀ a₀) := by
  have a := split_slide ((aligned_diagonal (z.group e 0) (-v.matrix)).split u)
  rw [h.starts,slide_inv,Sectional.block_mul c (a.mul (split_turn _ _)),
      Sectional.block_mul c a,sub_turn c,sub_slide c,sub_slide c]
  have y : (diagonal (z.group e 0) (-v.matrix)).submatrix a₀ a₀ =
      (-v.matrix).submatrix a₀ a₀ := by
    ext i j
    exact diagonal_in (p _ _ (c.mem i) (c.mem j)) _
  rw [y]

theorem inside_price (α : Fin k) {i : Fin m} (u : inside e F α i) :
    plan z e D v (α.val+1) i =
      grow (plan z e D v α) (v.plan.step α).hub (F α).item.len i := by
  unfold inside at u
  rw [h.price_step,raised,extend_eq u]

theorem outside_price (α : Fin k) {i : Fin m} (u : ¬inside e F α i) :
    plan z e D v (α.val+1) i = plan z e D v α i := by
  unfold inside at u
  rw [h.price_step,raised,extend_ne u]

theorem outside_map (α : Fin k) (c : Span C a₀)
    (u : Trial.Separate C (inside e F α)) :
    block a₀ (stageMap z e D v (α.val+1) α.isLt) =
      block a₀ (stageMap z e D v α.val α.isLt.le) := by
  have a : Trial.Separate (lift C) (lift (inside e F α)) :=
    fun i => by cases i <;> exact u _
  have x := z.confined e α
  have y := confined_basis (h.local_fan α) (h.fan_unit α)
  have p := confined_slide (fee_support z e v α)
  have w := confined_inv x (motion_rotate e (z.step α).good).unit
  have d : Trial.EqualOn (lift C) (stageMap z e D v (α.val+1) α.isLt)
      (stageMap z e D v α.val α.isLt.le) := by
    rw [h.step,partial_step]
    intro i j b g
    have right : (stageMap z e D v α.val α.isLt.le * (motion e (F α))⁻¹) i j =
        stageMap z e D v α.val α.isLt.le i j := by
      rw [Matrix.mul_apply]
      simp [w.column (a _ g),one_apply]
    rw [Matrix.mul_assoc (slide (feeAt z e v α)),←Matrix.mul_assoc]
    have fg : Trial.Confined (lift (inside e F α)) (fanAt v α * slide (feeAt z e v α)) :=
      confined_mul y p
    have t (k : H (Fin m)) : (fanAt v α * slide (feeAt z e v α)) i k =
        (1 : Polar.Change (Fin m) K) i k := by
      by_contra n
      exact a _ b (fg _ _ n).1
    rw [Matrix.mul_apply]
    simp only [t,one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
    exact right
  ext i j
  exact d _ _ ((span_lift c).mem i) ((span_lift c).mem j)


end Run

end
end FastLDMI.Tier.Replay
