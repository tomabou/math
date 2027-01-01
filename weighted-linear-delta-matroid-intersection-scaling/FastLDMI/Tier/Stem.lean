import FastLDMI.Tier.Sheet

/-!
# Positive components above an arbitrary lower layer

A positive component can be lengthened or shortened while its internal
coordinates remain deferred. Accumulated retouches are stored as a
single fan, independently of whether the component is sealed.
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

def Retag (C : V → Prop) (h : V) (f : V → K) (A M : Polar.Change V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ k, e k = h → block e A = basis (fan k (f ∘ e)) * block e M

def Agrees (C : V → Prop) (q r : V → ℤ) (A M : Polar.Change V K) :=
  (∀ i, C i → r i = q i) ∧ ∀ i j, C (slot i) → C (slot j) → M i j = A i j

structure Stem (P : Book V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (M : Polar.Change V K) (l : ℤ) (f : V → K) (p : V → ℤ) : Prop where
  positive : 0 < l
  center : C h
  ordinary : ∀ i, C i → P.mate i ≠ i
  parity : ∀ i, C i → p h % 2 = p i % 2
  ready : f h = 1 ∧ ∀ i, C i → f i ≠ 0 → p h ≤ p i
  prices : Shift C h p q l
  base : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → (P.tile e p M).Ordinary
  top : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ k, e k = h → (P.tile e q M).Good k

omit [Fintype V]

theorem Retag.refl : Retag C h (Star.unitVec K h) M M := by
  intro U _ _ e s k b
  have w := Retouch.refl (L := (1 : Matrix V V K)) s k b
  have r : (1 : Matrix V V K).submatrix e e = 1 := by ext; simp [one_apply,s.inj.eq_iff]
  rw [r,Matrix.mul_one] at w
  rw [← w,basis_one,Matrix.one_mul]

namespace Stem
variable (z : Stem P C h q M l f p)
include z

omit [Fintype U] [DecidableEq U] in
theorem row (s : Span C e) (b : e k = h) : Ready (p ∘ e) k (f ∘ e) := by
  refine ⟨by rw [Function.comp_apply,b,z.ready.1],fun i n => ?_⟩
  rw [Function.comp_apply,b]
  exact z.ready.2 _ (s.mem _) n

theorem good (s : Span C e) (b : e k = h) :
    ((P.tile e p M).rise k l).Good k := by
  rw [P.rise e p M k l (z.prices.view s b)]
  exact z.top s _ b

theorem retouch (y : Retag C h v N M) (a : v h = 1)
    (d : ∀ i, C i → v i ≠ 0 → q h ≤ q i) (r' : Shift C h q r δ) (u : 0 < l+δ) :
    Stem P C h r N (l+δ) (combine h f v) p := by
  have w := z.prices.add r'
  have step {U : Type} [Fintype U] [DecidableEq U] {e : U → V} {k : U}
      (s : Span C e) (b : e k = h) :
      (P.tile e p N).Ordinary ∧ (P.tile e r N).Good k := by
    have t : Ready (grow (p ∘ e) k l) k (v ∘ e) := by
      rw [← z.prices.view s b]
      exact ⟨by rw [Function.comp_apply,b,a],fun j n => by
        rw [Function.comp_apply,b]; exact d _ (s.mem j) n⟩
    have m := (z.good s b).refresh (z.base s) z.positive t u
    rw [P.act e p M (y s k b),P.rise e p N k _ (w.view s b)] at m
    exact m
  refine ⟨u,z.center,z.ordinary,z.parity,⟨by simp [combine,a,z.ready.1],?_⟩,w,?_,?_⟩
  · intro i m n
    by_cases t : h = i
    · rw [t]
    by_cases k : f i = 0
    · have j : v i ≠ 0 := fun r => n (by simp [combine,k,r,t])
      have y := d _ m j
      rw [z.prices _ z.center,z.prices _ m,if_pos rfl,if_neg (Ne.symm t)] at y
      have := z.positive; omega
    exact z.ready.2 _ m k
  · intro U _ _ e s
    obtain ⟨k,b⟩ := s.fill h z.center
    exact (step s b).1
  intro U _ _ e s k b
  exact (step s b).2

theorem congr (a : Agrees C q r M N) : Stem P C h r N l f p := by
  refine ⟨z.positive,z.center,z.ordinary,z.parity,z.ready,fun i m =>
    (a.1 i m).trans (z.prices i m),?_,?_⟩
  · intro U _ _ e s
    rw [Book.tile,block_eq s a.2]
    exact z.base s
  intro U _ _ e s k b
  have eq : r ∘ e = q ∘ e := funext fun i => a.1 _ (s.mem _)
  rw [Book.tile,block_eq s a.2,eq]
  exact z.top s k b

theorem face (closed : ∀ i, C i → C (P.mate i))
    (covered : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
      Span C e → ∀ k, e k = h → Covers (P.tile e q M) (P.quiet e) k (emptyPlane U K)) :
    Cluster P C h q M := by
  refine ⟨z.center,closed,fun _ a b => (z.ordinary _ a b).elim,fun i m => ?_,
    fun d => (z.ordinary _ z.center d).elim,z.top,covered⟩
  have w := z.parity i m
  rw [z.prices _ m,z.prices _ z.center,if_pos rfl]; split <;> omega

end Stem

end
end FastLDMI.Tier
