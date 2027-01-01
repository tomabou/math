import FastLDMI.Stability.Step
import FastLDMI.Arbor.Names

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ} {L M : Matrix V V K}
  {c : V → Bool} {τ : Twig V K} {x : Bed V K} {a : V → Twig V K} {l t : ℤ}
  {e : U → V} {k : U} {f : V → K}

def depth (i j : V) : Twig V K → ℤ
  | .point => 0
  | .pair _ _ => 0
  | .fork l _ x a => max 0 l + if x.m i = x.m j then depth i j (a (x.m i)) else 0

def joint (X : Store V K) (i j : V) : ℤ :=
  if X.m i = X.m j then depth i j (X.nodes (X.m i)) else 0

omit [Fintype V] [Field K] in
theorem depth_nonneg (i j : V) (τ : Twig V K) : 0 ≤ depth i j τ := by
  induction τ with
  | point | pair => simp [depth]
  | fork l f b a ih =>
    rw [depth]
    split
    · exact add_nonneg (le_max_left ..) (ih _)
    · exact add_nonneg (le_max_left ..) le_rfl

omit [Fintype V] [Field K] in
theorem joint_nonneg (X : Store V K) (i j : V) : 0 ≤ joint X i j := by
  rw [joint]
  split
  · apply depth_nonneg
  · exact le_rfl

def Closed (P : Input V K) (c : V → Bool) := ∀ i, c (P.mate i) = c i

def Sep (C : V → Prop) (c : V → Bool) (i j : V) := C i ∧ C j ∧ c i ≠ c j

def Small (C : V → Prop) (c : V → Bool) (τ : Twig V K) (t : ℤ) :=
  ∀ i j, Sep C c i j → depth i j τ ≤ t

def Reaches (C : V → Prop) (c : V → Bool) (τ : Twig V K) (t : ℤ) :=
  ∃ i j, Sep C c i j ∧ depth i j τ = t

omit [Fintype V] in
theorem depth_positive (v : Arbor.Real P C h q L τ)
    (m : Closed P c) (s : Sep C c i j) : 0 < depth i j τ := by
  obtain ⟨u,w,b⟩ := s
  cases v with
  | point y => exact (b (by rw [(y.singleton i).mp u,(y.singleton j).mp w])).elim
  | pair y =>
    unfold Closed at m
    rcases (y.two i).mp u with rfl|rfl <;> rcases (y.two j).mp w with rfl|rfl <;>
      exact (b (by first | rfl | exact m _ | exact (m _).symm)).elim
  | fork y _ =>
    rw [depth]
    have d := y.positive
    split
    · have a := depth_nonneg i j (K := K)
      exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le d (le_max_right ..)) (a _)
    · rw [add_zero]; exact lt_of_lt_of_le d (le_max_right ..)

omit [Fintype V] [Field K] in
theorem smaller (p : 0 < l) (n : Small C c (.fork l f x a) t) (i : V) :
    Small (region C x.m i) c (a i) (t-l) := by
  rintro r s ⟨⟨cr,er⟩,⟨cs,es⟩,d⟩
  have b := n r s ⟨cr,cs,d⟩
  rw [depth,er,es,if_pos rfl] at b
  omega

omit [Fintype V] [Field K] in
theorem lower_length (s : Sep C c i j) (n : Small C c (.fork l f x a) t) : l ≤ t := by
  have z := n _ _ s
  rw [depth] at z
  have b := depth_nonneg i j (a (x.m i))
  split at z <;> omega

end
end FastLDMI.Stability
