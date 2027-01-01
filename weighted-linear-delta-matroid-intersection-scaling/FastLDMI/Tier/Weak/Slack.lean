import FastLDMI.Tier.Weak.Test

/-! # Strict slack until the last instant implies both stopping obligations -/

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


structure Goal (P : Book V K) (x : Store V K) (L : Polar.Change V K)
    (t : Finset V) (p : V → ℤ) (b : ℕ) : Prop where
  active : ∃ a, Active P.toInput x t a
  above : ∀ i, P.mate i = i → p i ≤ x.q i
  move : ∀ i ∈ t, x.q i = p i + b
  wp : WP3 P (slide x.B * L) p

variable {k : ℕ}

namespace Goal
variable (v : Goal P x L t p b)
include v

theorem lower (e : Effect P x y L M g t k A) (s : k ≤ b) (i : V)
    (w : P.mate i = i) : p i ≤ y.q i := by
  by_cases a : i ∈ t
  · rw [e.low _ a,v.move _ a]; omega
  rw [e.other _ w a]; exact v.above _ w

theorem strict (e : Effect P x y L M g t k A) (s : k < b) (i : V)
    (u : i ∈ t) : p i < y.q i := by
  rw [e.low _ u,v.move _ u]; omega

theorem deny (e : Effect P x y L M g t k A) (s : k < b) (u : Singles P.toInput r)
    (f : ∀ i ∈ r, ∀ j ∈ r, i ≠ j → i ∈ t ∨ j ∈ t)
    (z : Cache P Y All y M) : Stopped y.m (tight y.q y.B) r := by
  intro i a
  have d := v.wp.move A
  rw [← e.total] at d
  obtain ⟨a,j,h,c,y₀⟩ := of_pivot z.toSheet u a
  have k₀ := d.slack c (u _ a) (u _ h) y₀
  have u₀ := v.lower e s.le i (u _ a)
  have u₁ := v.lower e s.le j (u _ h)
  rcases f i a j h c with p|p
  · have := v.strict e s i p; omega
  have := v.strict e s j p; omega

theorem safe (Y : Bin V K) (g : V → V) : Gliding.Weak.Safe P Y x L g t b := by
  obtain ⟨a,k⟩ := v.active
  constructor
  · intro y M A r b z _ e
    exact v.deny e b k.single (fun _ t _ _ _ => .inl t) z
  intro y M A r b z _ e i p
  refine v.deny e b ?_ ?_ z
  · intro j h
    rcases mem_insert.mp h with rfl|h
    · exact p
    exact k.single _ h
  intro j s l u n
  rcases mem_insert.mp s with rfl|s
  · exact .inr ((mem_insert.mp u).resolve_left n.symm)
  exact .inl s

end Goal

end
end FastLDMI.Tier.Weak
