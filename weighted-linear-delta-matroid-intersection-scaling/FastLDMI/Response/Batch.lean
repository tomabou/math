import FastLDMI.Response.Answer
import FastLDMI.Odd
import FastLDMI.Adapt

/-! # Packing all the physical rows into the deterministic P3 solver -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Response
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {Y : Rect K k n} {R : Matrix (Fin k) V K}

def forms (w : Path P D s) : Matrix (Fin k) V K :=
  Matrix.of fun i => w.L (i.val+1) (s i).hub

def problem (e : V ≃ Fin n) (A : Matrix V V K) (D : Finset V)
    (s : Fin k → Event V K) (R : Matrix (Fin k) V K) : Odd.Problem K n k :=
  ⟨A.submatrix e.symm e.symm,
    fun i j => decide (e.symm j ∈ (s i).scope) && decide (e.symm j ∈ D),
    R.submatrix id e.symm⟩

def cropped (e : V ≃ Fin n) (s : Fin k → Event V K) (Y : Rect K k n) :
    Matrix (Fin k) V K := Matrix.of fun i => crop (s i).scope (Y i ∘ e)

def Answers (w : Path P D s) (R : Matrix (Fin k) V K) :=
  ∀ i, Answer P D (s i) (w.L (i.val+1)) (R i)

def limits (e : V ≃ Fin n) (s : Fin k → Event V K) : Zones k n :=
  fun i j => decide (e.symm j ∈ (s i).scope)

omit [Fintype V] [Field K] in
@[simp] theorem limits_at (e : V ≃ Fin n) (s : Fin k → Event V K) (i : Fin k) (j : Fin n) :
    limits e s i j ↔ e.symm j ∈ (s i).scope := by simp [limits]

omit [Fintype V] [Field K] in
@[simp] theorem problem_set (e : V ≃ Fin n) (A : Matrix V V K) (D : Finset V)
    (s : Fin k → Event V K) (R : Matrix (Fin k) V K) (i : Fin k) (j : Fin n) :
    j ∈ mask ((problem e A D s R).sets i) ↔ e.symm j ∈ (s i).scope ∩ D := by
  simp [problem]

variable (w : Path P D s)
theorem labels (e : V ≃ Fin n) (i : Fin k) :
    Odd.Labels (problem e P.mat D s (forms w)) i e P.mat ((s i).scope ∩ D)
      (w.L (i.val+1) (s i).hub) := by
  constructor
  · ext; simp [problem]
  · intro; simp only [problem_set,Equiv.symm_apply_apply]
  ext; simp [problem,forms]

theorem family (e : V ≃ Fin n) (p : Alt P.mat) :
    Odd.Group.Family (problem e P.mat D s (forms w)) := by
  refine ⟨skew_sub p _,?_,fun i => (labels w e i).line (ready p (w.step i))⟩
  intro i j
  by_cases h : Disjoint (mask ((problem e P.mat D s (forms w)).sets i))
      (mask ((problem e P.mat D s (forms w)).sets j))
  · exact Or.inr (Or.inr h)
  obtain ⟨a,u,v⟩ := not_disjoint_iff.mp h
  simp only [problem_set,mem_inter] at u v
  rcases le_total i j with b|b
  · refine Or.inl (fun l t => ?_)
    rw [problem_set] at t ⊢
    exact inter_subset_inter (w.laminar b u.1 v.1) Subset.rfl t
  refine Or.inr (.inl (fun l t => ?_))
  rw [problem_set] at t ⊢
  exact inter_subset_inter (w.laminar b v.1 u.1) Subset.rfl t

theorem answers (h : (problem e P.mat D s (forms w)).Gives Y) : Answers w (cropped e s Y) := by
  intro i
  obtain ⟨z,a,b,n,u⟩ := (labels w e i).gives h
  refine ⟨z,a,b,n,?_⟩
  exact congrArg (crop (s i).scope) u

include w in
theorem ordered (e : V ≃ Fin n) : Adapt.Ordered (limits e s) := by
  intro i j a b u v c t
  simp only [limits_at] at u v t ⊢
  exact w.laminar a.le u v t

include w in
theorem starts (e : V ≃ Fin n) {i j : V} {t : ℕ} (a : t ≤ k)
    (g : (w.x t).m i ≠ (w.x t).m j)
    (r : ∀ l : Fin k, l.val = t → i ∈ (s l).scope ∧ j ∈ (s l).scope) :
    Sweep.Starts (limits e s) (e i) (e j) t := by
  refine ⟨a,fun b => ?_⟩
  simp only [limits_at,Equiv.symm_apply_apply]
  refine ⟨w.earlier g a,fun h => ?_⟩
  let l : Fin k := ⟨t,lt_of_le_of_lt h b.isLt⟩
  exact w.after (a:=l) (r l rfl).1 (r l rfl).2 h

end
end FastLDMI.Response
