import FastLDMI.Polar.Spike

/-!
# Swapping the two physical coordinates at an arbitrary set
-/
open Matrix Finset Sum
open scoped Matrix symmDiff
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {J D : Finset V} {P : Rep V K} {q : V → ℤ} {x : H V → K}

def changeAt (D : Finset V) : H V → H V
  | inl i => if i ∈ D then inr i else inl i
  | inr i => if i ∈ D then inl i else inr i

def turn (K : Type) [Field K] (D : Finset V) : Change V K :=
  (1 : Change V K).submatrix (changeAt D) id

def flipPrice (q : V → ℤ) (D : Finset V) (i : V) := if i ∈ D then -q i else q i

theorem turn_mv (D : Finset V) (x : H V → K) : turn K D *ᵥ x = x ∘ changeAt D := by
  change ((1 : Change V K) *ᵥ x) ∘ changeAt D = _
  rw [one_mulVec]

theorem turn_top (J D : Finset V) (x : H V → K) :
    top J (turn K D *ᵥ x) = top (J ∆ D) x := by
  rw [turn_mv]
  ext i
  by_cases y : i ∈ J <;> by_cases z : i ∈ D <;>
    simp [top,spot,changeAt,mem_symmDiff,y,z]

theorem turn_bot (J D : Finset V) (x : H V → K) :
    bot J (turn K D *ᵥ x) = bot (J ∆ D) x := by
  rw [turn_mv]
  ext i
  by_cases y : i ∈ J <;> by_cases z : i ∈ D <;>
    simp [bot,other,spot,changeAt,mem_symmDiff,y,z]

omit [Fintype V] in
theorem change_twice (D : Finset V) (j : H V) : changeAt D (changeAt D j) = j := by
  rcases j with i|i <;> by_cases e : i ∈ D <;> simp [changeAt,e]

theorem turn_twice (K : Type) [Field K] (D : Finset V) : turn K D * turn K D = 1 := by
  ext i j
  change ((1 : Change V K) * turn K D) (changeAt D i) j = _
  rw [Matrix.one_mul,turn,submatrix_apply,change_twice]; rfl

theorem turn_iso (K : Type) [Field K] (D : Finset V) : Iso (turn K D) := by
  constructor
  · apply unit_iff.mpr
    intro x g
    have t := congrArg (turn K D *ᵥ ·) g
    simpa only [mulVec_mulVec,turn_twice,one_mulVec,mulVec_zero] using t
  · intro x
    rw [energy_eq ∅,turn_top,turn_bot,← energy_eq]

omit [Fintype V] in
theorem turn_weight (K : Type) [Field K] (q : V → ℤ) (D : Finset V) :
    lead (price (flipPrice q D)) (price q) (turn K D) = turn K D := by
  ext i j
  rw [lead_apply,turn,submatrix_apply,id_eq,one_apply]
  by_cases e : changeAt D i = j
  · subst j
    rcases i with i|i <;> by_cases g : i ∈ D <;>
      simp [changeAt,price,flipPrice,g]
  · simp [e]

theorem turn_preserves (K : Type) [Field K] (q : V → ℤ) (D : Finset V) :
    Preserves (flipPrice q D) q (turn K D) := by
  refine ⟨turn_iso ..,?_⟩
  nth_rw 1 [← turn_weight K q D]
  exact Respects.eq_part .. 

theorem turn_shows (P : Rep V K) (J D : Finset V) :
    Shows (turn K D * P) J ↔ Shows P (J ∆ D) := by
  simp only [shows_iff,← mulVec_mulVec,turn_top]

theorem turn_on (P : Rep V K) (D : Finset V) :
    On (turn K D * P) x ↔ On P (turn K D *ᵥ x) := by
  refine ⟨fun g => ?_,fun g => ?_⟩
  · have e := g.map (turn K D)
    rwa [← Matrix.mul_assoc,turn_twice,Matrix.one_mul] at e
  · have e := g.map (turn K D)
    rwa [mulVec_mulVec,turn_twice,one_mulVec] at e

theorem turn_full_X (h : V) (x : H V → K) :
    X h (turn K univ *ᵥ x) = Y h x := by
  ext i
  rw [X,turn_top,top_switch,if_pos (mem_univ _)]
  rfl

theorem turn_full_Y (h : V) (x : H V → K) :
    Y h (turn K univ *ᵥ x) = X h x := by
  ext i
  rw [Y,turn_bot,bot_switch,if_pos (mem_univ _)]
  rfl

end FastLDMI.Polar
