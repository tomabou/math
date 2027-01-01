import FastLDMI.Tier.Weak.Slack
import FastLDMI.Pulse.Scalar

/-! # The two parity classes of tests -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}


def group (q : V → ℤ) (t : Finset V) (u : ℤ) := t.filter fun i => q i % 2 = u

@[simp] theorem member {u : ℤ} : i ∈ group q t u ↔ i ∈ t ∧ q i % 2 = u := by
  simp [group]

structure Schedule (m : ℕ) (δ : ℤ) (P : Book V K) (Y : Bin V K)
    (x : Store V K) (L : Polar.Change V K) (g : V → V)
    (t : Finset V) (p : V → ℤ) (b : ℕ) : Prop where
  cache : Cache P Y All x L
  normal : Normal m Y All x
  clear : Clear Y All x δ
  place : Place x g
  margin : (2:ℤ)*b ≤ δ
  single : Singles P.toInput t
  above : ∀ i, P.mate i = i → p i ≤ x.q i
  move : ∀ i ∈ t, x.q i = p i + b
  wp : WP3 P (slide x.B * L) p

namespace Schedule
variable (s : Schedule m δ P Y x L g t p b)
include s

theorem odd : Goal P x L (group x.q t 1) p b := by
  refine ⟨⟨1,fun i k => s.single _ (member.mp k).1,?_⟩,s.above,?_,s.wp⟩
  · exact fun i k => (member.mp k).2
  exact fun i k => s.move _ (member.mp k).1

theorem first : Gliding.Weak.Given m P Y x L g (group x.q t 1) b δ :=
  ⟨s.cache,s.normal,s.clear,by have := s.margin;omega,s.place,s.odd.active,s.odd.safe _ _⟩

theorem constant (z : Effect P x y L M g (group x.q t 1) b A)
    (u : i ∈ group x.q t 0) : y.q i = x.q i := by
  refine z.other _ (s.single i (member.mp u).1) ?_
  simp [(member.mp u).2]

theorem even (z : Effect P x y L M g (group x.q t 1) b A) :
    Goal P y M (group x.q t 0) p b := by
  refine ⟨⟨0,fun i k => s.single _ (member.mp k).1,?_⟩,s.odd.lower z le_rfl,?_,?_⟩
  · intro i k; rw [s.constant z k]; exact (member.mp k).2
  · intro i k; rw [s.constant z k]; exact s.move _ (member.mp k).1
  rw [z.total]
  exact s.wp.move _

theorem second (z : Effect P x y L M g (group x.q t 1) b A)
    (w : Cache P Y All y M) (r : Normal m Y All y) (f : Clear Y All y (δ-b))
    (k : Place y g) : Gliding.Weak.Given m P Y y M g (group x.q t 0) b (δ-b) :=
  ⟨w,r,f,by have := s.margin;omega,k,(s.even z).active,(s.even z).safe _ _⟩

end Schedule

end
end FastLDMI.Tier.Weak
