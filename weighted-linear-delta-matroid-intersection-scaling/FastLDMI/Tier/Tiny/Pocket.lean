import FastLDMI.Tier.Tiny.Clean

/-! # Passing a single bottom component to the ordinary solver -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Isle

structure Pocket (m : ℕ) (P : Book V K) (Y : Bin V K) (C : Finset V)
    (h : V) (x : Store V K) (L : Polar.Change V K) : Prop where
  stored : Stored P Y (inside C) h x.q L (x.nodes h)
  clipped : Clipped m Y (inside C) h (x.nodes h)
  empty : EmptyOn Y (inside C)
  one : ∀ i ∈ C, x.m i = h
  zero : ∀ i ∈ C, ∀ j ∈ C, x.B i j = 0
  bound : C.card < m

namespace Pocket
variable (g : Pocket m P Y C h x L)
include g

theorem outer (s : Span (inside C) e) : x.B.submatrix e e = 0 :=
  Matrix.ext fun i j => g.zero _ (s.mem i) _ (s.mem j)

theorem scope (i : V) (p : i ∈ C) : region (inside C) x.m (x.m i) = inside C := by
  ext j
  exact ⟨And.left,fun y => ⟨y,(g.one _ y).trans (g.one _ p).symm⟩⟩

theorem cache : Cache P Y (inside C) x L := by
  have same : ∀ i ∈ C, Stored P Y (region (inside C) x.m (x.m i)) (x.m i) x.q L
      (x.nodes (x.m i)) := by
    intro i p; rw [g.scope i p,g.one i p]
    exact g.stored
  refine ⟨⟨?_,fun _ p => (same _ p).face,?_,?_,?_,?_,?_⟩,same⟩
  · intro i p
    rw [g.one i p,g.one h g.stored.face.center]
  · intro i j t u _
    rw [g.one _ t,g.one _ u]
  · intro i j p q v
    exact (v (g.zero _ p _ q)).elim
  · intro i j p q
    rw [g.zero _ p _ q,g.zero _ q _ p,neg_zero]
  · exact fun _ p => g.zero _ p _ p
  intro i j p q v
  exact (v (g.zero _ p _ q)).elim

theorem normal : Normal m Bin.empty (inside C) x := by
  intro i p
  rw [g.scope i p,g.one i p]
  exact clean g.clipped g.empty ⟨h,g.stored.face.center⟩ (fun _ _ => rfl)

theorem forest : ∃ X : Matrix V V K, Alt X ∧ Component (inside C) L X ∧
    Forest (P.plain X) (inside C) x (zBlock L) := by
  obtain ⟨X,a,b⟩ := component g.stored g.empty
  refine ⟨X,a,b,g.cache.restore g.empty ?_ a⟩
  intro U _ _ e s
  rw [g.outer s,slide_zero,Matrix.one_mul]
  exact b s

end Pocket

end
end FastLDMI.Tier.Tiny
