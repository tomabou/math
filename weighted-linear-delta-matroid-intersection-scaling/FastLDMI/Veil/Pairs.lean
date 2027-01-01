import FastLDMI.Veil.Local

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Veil
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Shade.Stamp V K)} {c : Shade.Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}
open Shade
variable {X' Y' : Stripe V K} {L' M' : Matrix V V K}

def Paired (C : Finset V) (m : V → V) (A : Matrix V V K) :=
  ∀ i ∈ C, ∀ j ∈ C, A i j ≠ 0 → i = j ∨ i = m j

theorem paired [DecidableEq K] {c : ℕ} (w : Given n c P Q C D h x L)
    (s : Solved n P Q C h x.q L (x.nodes h) z M)
    (b : History n (c*D.card) P Q D C h x.q L (x.nodes h) z M)
    (u : Run P C x L r) (v : Run Q C z.out M r') :
    Paired C P.mate (middle (mask D r c) r r' z.rotation) := by
  have a : Alt Q.mat := by rw [w.raise.mat];exact w.raise.alt
  have d := compatible w s b u v
  intro i g j k p
  rw [coincidence a w.forest s u v _ g k] at p
  obtain ⟨_,_,_,u⟩ := u
  obtain ⟨_,_,_,v⟩ := v
  have e : (subproblem C P).mate = (subproblem C Q).mate := by
    simp [subproblem,w.raise.same]
  rw [middle,factor u v] at p
  have t := local_ratio u v e (Isle.alt a C) (closed ..) d p
  rw [same_piece v] at t
  simpa only [subproblem,pad,if_pos k,w.raise.same] using t

theorem pair_costed_entry {W : Type} (v : Paired C m A) (p : ∀ i ∈ C, m i ∈ C)
    (q : ∀ i ∈ C, m i ≠ i) (E : Matrix W V K) (i : W) (k : j ∈ C) :
    (∑ u ∈ C, E i u * A u j) = E i j * A j j + E i (m j) * A (m j) j := by
  have w : ({j,m j} : Finset V) ⊆ C :=
    insert_subset k (singleton_subset_iff.mpr (p _ k))
  rw [← sum_subset w, sum_pair (q j k).symm]
  intro u b d
  have z : A u j = 0 := by
    by_contra n
    exact d (by simpa using v u b j k n)
  rw [z,mul_zero]


end
end FastLDMI.Veil
