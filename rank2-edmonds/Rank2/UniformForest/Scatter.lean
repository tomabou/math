import Rank2.UniformForest.Offsets

/-! Scatter each row to its unique slot. Each write consumes the old
output buffer. The slot bounds follow from the actual owner counts. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

namespace Slots
variable {x : Owners n m} {i j : Fin n} {r s : Fin m}
variable {z : Positions n m} {b₀ : RowBase m}

abbrev Flat (n : ℕ) := Vector (Option (Fin n)) n

def destination (z : Positions n m) (b₀ : RowBase m) (r : Fin m) (i : Fin n) :=
  b₀.2.get r+z.index.get i

def Scattered (x : Owners n m) (k : ℕ) (v : Flat n) : Prop :=
  ∀ (i : Fin n), i.val < k → ∀ (r : Fin m) (h : x.get i=some r),
    v.get ⟨place x r i,place_bound h⟩ = some i

/-- Read and branch on owner, fetch the two offsets, add, check the
bound, write and return the result handle. -/
def scatterAt (x : Owners n m) (z : Positions n m) (b₀ : RowBase m)
    (i : Fin n) (v : Flat n) : Run (Flat n) :=
  match x.get i with
  | none => .step v 10
  | some r =>
    let j := destination z b₀ r i
    if h : j < n then .step (v.set j (some i) h) 24 else .step v 20

def scatter (x : Owners n m) (z : Positions n m) (b₀ : RowBase m) :=
  pass (clear n none) (sweep (scatterAt x z b₀))

theorem correct_dest (hz : Prefix x n z) (hb : Starts x m b₀) (hi : x.get i = some r) :
    destination z b₀ r i = place x r i := by
  rw [destination,place,hb.stored r r.isLt,hz.index i i.isLt r hi]

theorem scatter_step (hz : Prefix x n z) (hb : Starts x m b₀)
    (i : Fin n) (v : Flat n) (hv : Scattered x i.val v) :
    Post (scatterAt x z b₀ i v) 24 0 (Scattered x (i.val+1)) := by
  unfold scatterAt
  cases he : x.get i with
  | none =>
    refine ⟨fun j hj r hr => ?_,show 10 ≤ 24 by decide,le_rfl⟩
    have hn : j ≠ i := by rintro rfl;rw [he] at hr;contradiction
    exact hv j (by omega) r hr
  | some u =>
    simp only [correct_dest hz hb he,dite_eq_left (place_bound he)]
    refine ⟨fun j hj r hr => ?_,le_rfl,le_rfl⟩
    change (v.set (place x u i) (some i) (place_bound he))[place x r j]'(place_bound hr) = _
    rw [Vector.getElem_set]
    split
    next h => exact congrArg some (place_inj he hr h)
    next h =>
      have hn : j ≠ i := by
        rintro rfl
        rw [he] at hr
        cases hr
        exact h rfl
      exact hv j (by omega) r hr

def scatterW (n : ℕ) := 39*n+18

theorem scatter_ok (hz : Prefix x n z) (hb : Starts x m b₀) :
    Post (scatter x z b₀) (scatterW n) 0 (Scattered x n) := by
  let v : Flat n := (clear n none).val
  have h₀ : Scattered x 0 v := fun _ h => (by omega)
  have h := sweep_ok h₀ (scatter_step hz hb)
  refine ⟨h.val,?_,max_le le_rfl h.peak⟩
  change 6*n+6+4+(sweep (scatterAt x z b₀) v).work ≤ _
  have hw := h.work
  unfold sweepW at hw
  unfold scatterW
  omega

end Slots
end Rank2.UniformForest
