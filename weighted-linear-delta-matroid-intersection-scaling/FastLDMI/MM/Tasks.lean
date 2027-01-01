import FastLDMI.MM.ElimBound
import FastLDMI.ScalingCode

/-!
Execution graphs for composition with the outer algorithm. Each relation
requires equality of the entire output and exact elapsed time to a single
evaluation of a fixed program. Bounds are conclusions of theorems.
-/

namespace FastLDMI.MM

private theorem same_result {B : Type} {z : Result B} {x y : B} {u v : ℕ}
    (h : z = ⟨x,u⟩) (g : z = ⟨y,v⟩) : x = y ∧ u = v :=
  Result.mk.inj (h.symm.trans g)

namespace Seed
variable {F : Type} [CommRing F] {m n k : ℕ}

def productTask (s : Seed) (N : ℕ) :
    Scaling.Task (Inputs F m n k) (Mat F m n) :=
  fun x y t => s.run N x.1 x.2 = ⟨y,t⟩

theorem product_deterministic (s : Seed) (N : ℕ) :
    Scaling.Task.Deterministic (productTask (F := F) (m := m) (n := n) (k := k) s N) :=
  fun h g => same_result h g

theorem product_total (s : Seed) (N : ℕ) (x : Inputs F m n k) :
    ∃ y t, s.productTask N x y t :=
  ⟨_,_,rfl⟩

end Seed

namespace Schur
variable {F : Type} [Field F] [DecidableEq F] {m n : ℕ} {s : Seed}

def inverseTask (s : Seed) : Scaling.Task (Rect F m n) (Rect F n m) :=
  fun A G t => generalized s A = ⟨G,t⟩

def eliminateTask (s : Seed) : Scaling.Task (Rect F m n) (Report F m n) :=
  fun A z t => eliminate s A = ⟨z,t⟩

def pivotTask (s : Seed) : Scaling.Task (Sq F m × Flags m) (Bool × Sq F m) :=
  fun x z t => principal s x.2 x.1 = ⟨z,t⟩

theorem inverse_deterministic (s : Seed) :
    Scaling.Task.Deterministic (inverseTask (F := F) (m := m) (n := n) s) :=
  fun h g => same_result h g

theorem eliminate_deterministic (s : Seed) :
    Scaling.Task.Deterministic (eliminateTask (F := F) (m := m) (n := n) s) :=
  fun h g => same_result h g

theorem pivot_deterministic (s : Seed) :
    Scaling.Task.Deterministic (pivotTask (F := F) (m := m) s) :=
  fun h g => same_result h g

theorem inverse_total (hs : Good s) (A : Rect F m n) :
    ∃ G t, inverseTask s A G t ∧ Profile A G ∧ t ≤ budget s F m n (depth m n) :=
  ⟨(generalized s A).value,(generalized s A).cost,rfl,
    generalized_profile hs A, generalized_le hs A⟩

theorem eliminate_total (hs : Good s) (A : Rect F m n) :
    ∃ z t, eliminateTask s A z t ∧ ValidReport A z ∧ t ≤ budget s F m n (depth m n) :=
  ⟨(eliminate s A).value,(eliminate s A).cost,rfl,
    eliminate_valid hs A, eliminate_le hs A⟩

theorem pivot_total (hs : Good s) (A : Sq F m) (b : Flags m) :
    ∃ z t, pivotTask s (A,b) z t ∧ PivotResult A b z ∧ t ≤ budget s F m m (depth m m) :=
  ⟨(principal s b A).value,(principal s b A).cost,rfl,
    principal_valid hs b A, principal_le hs b A⟩

end Schur

end FastLDMI.MM
