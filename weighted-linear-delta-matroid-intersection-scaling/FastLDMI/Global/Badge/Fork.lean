import FastLDMI.Global.Badge.Universal

/-! # Correctness of the full projected physical update at a positive branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}
    {o : W ≃ U} {s : Slots U}


def Info.jump (X : Info V K) (x : Bed V K) (e : U → V) (k p : U)
    (φ : V → K) (l : ℤ) (u : Record U K) (w : U → ℤ) :=
  Shadow.jump k p w l u (X.probe x e k φ) (X.transform.submatrix e e *ᵥ (φ ∘ e))

structure Fork (C : V → Prop) (X Y : Info V K) (e : U → V) (k p : U)
    (x : Bed V K) (φ : V → K) (l : ℤ) (s : Slots U) (u : Record U K) (w : U → ℤ) : Prop where
  span : Span C e
  layout : Frame X x e s
  pivot : X.probe x e k φ p ≠ 0
  exact : Heavy.Exact k s (X.contact x e) (X.probe x e k φ) (X.price ∘ e) (x.q (e k)) u w
  stamp : Stamp X Y e k u
  off : Contained C Y
  rates : Y.price ∘ e = grow w k l
  physical : Y.physical.submatrix e e = X.jump x e k p φ l u w * X.physical.submatrix e e
  transform : Y.transform.submatrix e e =
    X.jump x e k p φ l u w * X.transform.submatrix e e * (fan k (φ ∘ e))ᵀ

namespace Fork
variable {p : U} {w : U → ℤ} (f : Fork C X Y e k p x φ l s u w)
    (d : Ready P C x L X) (a : Branch P C h q M l φ x L) (m : e k = h)
include f

theorem separate : Function.Injective (Y.height ∘ e) := by
  have z : ∀ i, i ≠ k → i ∈ u.indices := fun i n => by simp [f.exact.covers_all,n]
  intro i j v
  simp only [Function.comp_apply,f.stamp.height] at v
  split_ifs at v with t r r
  · exact t.trans r.symm
  · exact ((f.exact.pos _ (z _ r)).ne' v.symm).elim
  · exact ((f.exact.pos _ (z _ t)).ne' v).elim
  exact f.exact.distinct (z _ t) (z _ r) v

include d a m

theorem fill : Filled C h q M Y := by
  apply filled f.span f.off f.separate
  · rw [← m,a.prices _ (f.span.mem k),if_pos m]
    have y := congrFun f.rates k
    simpa [grow,Function.comp,f.exact.pivot] using y
  · rw [f.transform,f.physical,a.map f.span _ m,d.factors a.low f.span,transpose_mul]
    simp only [Matrix.mul_assoc]
  have z : Shadow.Chosen k p s (X.contact x e) (X.probe x e k φ) (X.price ∘ e) (x.q ∘ e)
      (X.transform.submatrix e e) (X.grade.submatrix e e) (φ ∘ e) u w :=
    ⟨d.grading a.low f.span,a.row f.span m,rfl,f.pivot,f.exact⟩
  have r : q ∘ e = grow (x.q ∘ e) k l := by
    funext i
    simp [a.prices _ (f.span.mem i),grow,← m,f.span.inj.eq_iff]
  rw [f.transform,f.rates,r,f.stamp.grade]
  exact z.arm a.positive

theorem solve (t : Alt P.mat) (v : Honest P) : Solved P C h q M Y :=
  ⟨f.fill d a m,fun r _ g => f.stamp.universal d a f.span m f.layout f.exact.toCorrect t v r g⟩

end Fork

end
end FastLDMI.Global.Badge
