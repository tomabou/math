import FastLDMI.Tier.Stem

/-!
# Visible positive components
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V} {a : W → U}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

structure Branch (P : Book V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (M : Polar.Change V K) (l : ℤ) (f : V → K) (x : Bed V K)
    (A : Polar.Change V K) : Prop extends Stem P C h q M l f x.q where
  low : Sheet P C x A
  split : ∃ i, C i ∧ x.m i ≠ x.m h
  map : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ k, e k = h →
      block e M = fuse k (f ∘ e) (x.B.submatrix e e) * block e A

namespace Branch
omit [Fintype V]
variable (z : Branch P C h q M l f x A)
include z

theorem lower (s : Span C e) (b : e k = h) :
    Table.node (name (x.m ∘ e)) (P.parts e x.q A (name (x.m ∘ e)))
      (x.B.submatrix e e) k (f ∘ e) = P.tile e x.q M := by
  rw [Table.node,z.low.merge s,P.act e x.q A (z.map s k b)]

theorem cover (s : Span C e) (b : e k = h) :
    Covers (P.tile e q M) (P.quiet e) k (emptyPlane U K) := by
  obtain ⟨a,w⟩ := z.low.heads s
  have c := branch (z.low.children s w) (z.low.alt s) (z.low.allowed s) (z.row s b)
    z.positive (z.low.masks s w)
  rw [P.quiet_eq e,z.lower s b,P.rise e x.q M k l (z.prices.view s b)] at c
  exact c

theorem face : Cluster P C h q M :=
  z.toStem.face (fun _ m => z.low.mate m) (fun s _ b => z.cover s b)

theorem retouch (y : Retag C h v N M) (a : v h = 1)
    (d : ∀ i, C i → v i ≠ 0 → q h ≤ q i) (r' : Shift C h q r δ) (u : 0 < l+δ) :
    Branch P C h r N (l+δ) (combine h f v) x A := by
  refine ⟨z.toStem.retouch y a d r' u,z.low,z.split,?_⟩
  intro U _ _ e s k b
  rw [y s k b,z.map s k b,← Matrix.mul_assoc,combine_view s b,
    fuse_compose (show (v ∘ e) k = 1 by rw [Function.comp_apply,b,a])]

theorem length (r' : Shift C h q r δ) (u : 0 < l+δ) :
    Branch P C h r M (l+δ) f x A := by
  have a := z.retouch Retag.refl (by simp) (fun i _ v => by
    by_cases p : h = i
    · rw [p]
    exact (v (by simp [p])).elim) r' u
  simpa [combine] using a

theorem congr (a : Agrees C q r M N) : Branch P C h r N l f x A := by
  refine ⟨z.toStem.congr a,z.low,z.split,?_⟩
  intro U _ _ e s k b
  rw [block_eq s a.2,z.map s k b]

end Branch

end
end FastLDMI.Tier
