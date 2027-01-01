import FastLDMI.Rebuild.Root

/-!
# The physical meaning of a compressed origin

The stored support need not be regular. The isometry from the raw
coordinates to the root sends the original graph, with the indicated
coordinates exchanged, to the horizontal graph. This property composes
through the horizontal comparisons used in reconstruction.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle
noncomputable section

variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]
  {g : V → I} {T : Table.Tables g K} {a : Heads g}
  {S : Table V K} {h : V} {J : Finset V} {q : V → ℤ} {P E : Rep V K}
  {A : Prop} {D : Finset V → Prop} {v f r : V → K} {B : Matrix V V K}
  {M : ∀ i, Finset (Part g i) → Prop} {R : Family g K} {l : ℤ}

variable {L U W : Change V K} {d s : Finset V}

def Represents (U : Change V K) (B : Matrix V V K) (d : Finset V) :=
  Iso U ∧ Displays (U * turn K d) B

theorem turn_combine (K : Type) [Field K] (d s : Finset V) :
    turn K (d ∆ s) = turn K d * turn K s := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,turn_mv,turn_mv,turn_mv]
  ext j
  simp only [Function.comp_apply]
  congr 1
  rcases j with j|j <;> by_cases a : j ∈ d <;> by_cases b : j ∈ s <;>
    simp [changeAt,mem_symmDiff,a,b]

theorem horizontal (m : Iso L) (e : Horizontal L) :
    Same (L * graph univ 0) (graph univ 0) := by
  apply Same.symm
  apply Same.eq_of_on (m.map (coord_plane _)) (coord_plane _)
  rintro _ ⟨x,rfl⟩
  rw [← mulVec_mulVec,graph_horizontal,zero_mulVec]
  apply e
  have z : On (graph univ (0 : Matrix V V K)) (graph univ 0 *ᵥ x) := ⟨x,rfl⟩
  rw [graph_horizontal,zero_mulVec] at z
  exact z

theorem Represents.test (h : Represents U B d) (s : Finset V) :
    Shows (U * graph s 0) ∅ ↔ Reg B (d ∆ s) := by
  rw [symmDiff_comm,← h.2.test (h.1.mul (turn_iso ..)),Matrix.mul_assoc,
    ← ((turn_coord K d (s ∆ d)).map _).test]
  have e : s ∆ d ∆ d = s := by ext; grind
  rw [e]

theorem Represents.change (y : Represents U B d) (m : Iso L) (w : Iso W)
    (r : Horizontal L) (p : L * U = W * turn K s) :
    Represents W B (s ∆ d) := by
  refine ⟨w,?_⟩
  unfold Displays
  rw [turn_combine,← Matrix.mul_assoc,← p,Matrix.mul_assoc,Matrix.mul_assoc L,← Matrix.mul_assoc U]
  exact ((y.2.map L)).trans (horizontal m r)

theorem Represents.of_screen {A X : Matrix V V K} (b : Alt B) (a : Alt A)
    (p : Pivot B d A) (u : IsUnit X.det) :
    Represents (screen X A) B d := by
  refine ⟨screen_iso u a,?_⟩
  apply Same.symm
  apply Same.eq_of_on (((screen_iso u a).mul (turn_iso ..)).map ((graph_plane ..).mpr b))
    (coord_plane _)
  rintro _ ⟨x,rfl⟩
  rw [graph_horizontal,zero_mulVec,← mulVec_mulVec,← mulVec_mulVec,screen_zero u]
  exact pivot_horizontal p _ ((graph_horizontal ..).mp ⟨x,rfl⟩)

end
end FastLDMI.Tier
