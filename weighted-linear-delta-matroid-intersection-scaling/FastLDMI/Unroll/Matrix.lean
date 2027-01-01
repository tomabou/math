import FastLDMI.Unroll.Count

/-! # One sparse row suffices to restore the old basis -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Unroll
open Polar Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {e : U → V} {k : U} {C : V → Prop}
  {P : Input V K} {D : Finset V} {x : Stripe V K} {i j h : V}
  {L M : Matrix V V K} {l : ℤ} {b : Bed V K} {a : V → Twig V K} {f : V → K}

omit [Fintype V] [Fintype U] in
theorem fan_view (s : Span C e) (v : e k = h) (f : V → K) :
    (fan h f).submatrix e e = fan k (f ∘ e) := by
  subst h
  ext i j
  by_cases t : i = k
  · subst i; simp [fan]
  simp [fan,t,s.inj.eq_iff,one_apply]

omit [Fintype V] [Fintype U] in
theorem border_fan (u : C h) (v : ∀ j, f j ≠ 0 → C j) : Borderless C (fan h f) := by
  intro i j w
  by_cases d : i = h
  · subst i
    rw [fan,updateRow_self] at w
    exact iff_of_true u (v j w)
  rw [fan,updateRow_ne d,one_apply] at w
  have : i = j := by by_contra t; exact w (if_neg t)
  rw [this]

theorem fan_retouch (u : C h) (v : ∀ j, f j ≠ 0 → C j) (L : Matrix V V K) :
    Retouch C h f (fan h f * L) L := by
  intro W _ _ y s k w
  rw [(border_fan u v).left s,fan_view s w]

theorem other_row (n : i ≠ h) (f : V → K) (M : Matrix V V K) :
    (fan h f * M) i = M i := by
  ext j
  rw [Matrix.mul_apply,fan,updateRow_ne n]
  exact congrFun (congrFun (Matrix.one_mul M) i) j

namespace Opens
variable (o : Opens P D x L h l f b M a)
include o

omit [Fintype V] in
theorem localBlock : Borderless (fun i => x.m i = h) (restore x h L M) := by
  intro i j n; simp only [o.finer (o.block n)]

theorem matrix :
    L = fan h (emit x h l f b).row * restore x h L M := by
  classical
  let C := fun i => x.m i = h
  let d := (emit x h l f b).row
  have z : ∀ j, d j ≠ 0 → C j := by
    intro j n; by_contra w; exact n (if_neg w)
  let s := Span.subtype C
  let y : Subtype C := ⟨h,o.fixed⟩
  have m : L.submatrix (Subtype.val : Subtype C → V) (Subtype.val : Subtype C → V) =
      (fan h d * restore x h L M).submatrix Subtype.val Subtype.val := by
    rw [o.branch.map s y rfl,fan_retouch (show C h from o.fixed) z _ s y rfl]
    have w : f ∘ (Subtype.val : Subtype C → V) = d ∘ Subtype.val :=
      funext fun i => (if_pos i.property).symm
    rw [w]
    congr 1
    exact Matrix.ext fun i j => (if_pos ⟨i.property,j.property⟩).symm
  ext i j
  by_cases t : C i
  · by_cases u : C j
    · exact congrFun (congrFun m ⟨i,t⟩) ⟨j,u⟩
    have e : Borderless C L := o.valid.block.border h
    have r := (border_fan (show C h from o.fixed) z).mul o.localBlock
    exact (show L i j = 0 by by_contra n; exact u ((e n).mp t)).trans
      (show (fan h d * restore x h L M) i j = 0 by by_contra n; exact u ((r n).mp t)).symm
  rw [other_row (show i ≠ h from fun w => t (w.symm ▸ o.fixed))]
  exact (if_neg (fun w => t w.1)).symm

end Opens
end
end FastLDMI.Unroll
