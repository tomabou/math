import FastLDMI.Stability.Invariant

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}

def flag (c : V → Bool) : Change V K :=
  Matrix.diagonal fun i => if Sum.elim c c i then 1 else 0

def project (T : Table V K) (c : V → Bool) := carry T.map (flag c)

variable {T : Table V K} {c : V → Bool} {t l : ℤ}

theorem flag_apply (c : V → Bool) (u : H V → K) (i : H V) :
    (flag c *ᵥ u) i = if Sum.elim c c i then u i else 0 := by
  simp [flag,Matrix.mulVec_diagonal,ite_mul]

theorem flag_keeps (c : V → Bool) (J : Finset V) :
    Keeps (flag c) (graph J (0 : Matrix V V K)) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨fun i => if c i then x i else 0,?_⟩
  rw [graph_vec,graph_vec,zero_mulVec,zero_mulVec]
  funext i
  rw [flag_apply]
  cases i with
  | inl i => by_cases e : i ∈ J <;> simp [put,e]
  | inr i => by_cases e : i ∈ J <;> simp [put,e]

theorem project_keeps (u : T.Safe) (c : V → Bool) (J : Finset V) :
    Keeps (project T c) (T.state J) := by
  rintro _ ⟨x,rfl⟩
  rw [Table.state,← mulVec_mulVec,project,carry_mv,mulVec_mulVec _ T.map⁻¹ T.map,
    nonsing_inv_mul _ u.iso.unit,one_mulVec]
  exact ((flag_keeps c J) _ ⟨x,rfl⟩).map T.map

theorem project_offers (u : T.Safe) (w : Fits T.q t (project T c)) (v : T.offers P) :
    Keeps (front T.q t (project T c)) P := by
  obtain ⟨J,j,e⟩ := v
  exact (project_keeps u c J).leading w (u.plane J) e

theorem project_act (T : Table V K) (c : V → Bool) (R : Change V K) :
    project (T.act R) c = carry R (project T c) := carry_carry ..

theorem project_rise (T : Table V K) (c : V → Bool) (h : V) (l : ℤ) :
    project (T.rise h l) c = project T c := rfl

theorem plain (u : T.Safe) {b : Bool} (s : ∀ i, c i = b) :
    project T c = if b then 1 else 0 := by
  have e : flag c = (if b then 1 else (0 : Change V K)) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    funext j
    rw [flag_apply,show Sum.elim c c j = b from by cases j <;> apply s]
    split
    · rw [one_mulVec]
    · rw [zero_mulVec]; rfl
  rw [project,carry,e]
  split
  · rw [Matrix.mul_one,mul_nonsing_inv _ u.iso.unit]
  · simp

theorem plain_order (u : T.Safe) {b : Bool} (s : ∀ i, c i = b) :
    Fits T.q 0 (project T c) ∧ front T.q 0 (project T c) = if b then 1 else 0 := by
  rw [plain u s]
  simp only [Fits,front,add_zero]
  split
  · exact ⟨Respects.one _,lead_one _⟩
  · refine ⟨Respects.zero ..,?_⟩
    ext; simp [lead_apply]

end
end FastLDMI.Stability
