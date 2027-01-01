import FastLDMI.Numeric.Scaling
import FastLDMI.ReductionScaling

/-!
# From physical entry and search operations to integer LDMI

The matrix of a new digit may need extra terminal capacity to realize
branches of the price forest. The caller can reserve a constant multiple
of the original linear dimension. This is done by an explicit program
on the size reference immediately before the scaling pass.
-/

namespace FastLDMI.Reduction.Physical

open Scaling Numeric.Dispatch
open LDMI (inputSize Alt)
open Finset

set_option synthInstance.maxSize 1600
set_option maxHeartbeats 1200000

variable {K S : Type} {t m n x y : ℕ} {entry read u f α k W : ℕ}
    {C : Entries t m (labels n x y) (X n x y K) S}
    {E : Engine t m (I n x y) K S} {A : X n x y K}

/-- Multiply the scalar size argument by a small constant. The other
fields, including the whole weight table, are passed by reference. -/
def reserve {Y : Type} {i : ℕ} (k : ℕ) (small : k ≤ 256) :
    Code (fun a : Arg Y i => (a.1,(k : ℤ)*a.2.1,a.2.2)) :=
  let p := Code.src (Arg Y i)
  .pair p.l (.pair ((Code.num k small).mul p.r.l) p.r.r)

theorem reserve_ticks {Y : Type} {i : ℕ} (small : k ≤ 256) (a : Arg Y i) :
    (reserve k small).time a = 22 := rfl

def reserved (C : Entries t m (labels n x y) (X n x y K) S)
    (E : Engine t m (I n x y) K S) (k : ℕ) (small : k ≤ 256) : Stage n x y K :=
  Task.seq (reserve k small).run (Driver.optimize (C.program E))

theorem reserved_iff (small : k ≤ 256) (eq : E.n = k * dim n x y)
    {b : Bits n x y} {d : Costs n x y} {time : ℕ} :
    reserved C E k small (A,dim n x y,d) b time ↔
      ∃ r, Driver.optimize (C.program E) (A,E.n,d) b r ∧ time = 22 + r + 1 := by
  constructor
  · rintro ⟨v,a,r,⟨rfl,rfl⟩,run,rfl⟩
    rw [eq,Nat.cast_mul]
    exact ⟨r,run,rfl⟩
  · rintro ⟨r,run,rfl⟩
    rw [eq,Nat.cast_mul] at run
    exact ⟨_,_,r,⟨rfl,rfl⟩,run,rfl⟩

variable [Field K]

theorem handles_numeric (eq : E.n = dim n x y)
    (h : C.Laws E A (Complete A) entry read u α)
    (rate : Rate E.data.M E.Q u f) :
    Handles (C.program E) A (Entries.priceBound E entry read f α) := by
  unfold Handles
  rw [← eq]
  exact ⟨_,h.digits rate,fun _ _ => Entries.Stored.optimum⟩

theorem solves_reserved (det : C.Functional E) (small : k ≤ 256) (pos : 0 < k)
    (eq : E.n = k * dim n x y) (h : C.Laws E A (Complete A) entry read u α)
    (rate : Rate E.data.M E.Q u f) {c : Costs n x y}
    (hc : ∀ i, (c i).natAbs ≤ sourceBound (dim n x y) W) :
    Solves (reserved C E k small) A c
      (23 + driverCost E.n W (Entries.priceBound E entry read f α)) := by
  have fits : ∀ i, (c i).natAbs ≤ sourceBound E.n W := by
    intro i
    exact (hc i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      rw [eq]
      simpa using Nat.mul_le_mul_right (dim n x y) pos)) _)
  obtain ⟨v,r,run,opt,cost⟩ := h.optimize det rate c fits
  change r ≤ driverCost E.n W (Entries.priceBound E entry read f α) at cost
  constructor
  · refine ⟨(v,22+r+1),(reserved_iff small eq).mpr ⟨r,(run v r).mpr ⟨rfl,rfl⟩,rfl⟩,?_⟩
    rintro ⟨a,s⟩ e
    obtain ⟨p,l,z⟩ := (reserved_iff small eq).mp e
    obtain ⟨first,second⟩ := (run a p).mp l
    exact Prod.ext first (by simpa [second] using z)
  · intro a s e
    obtain ⟨p,l,z⟩ := (reserved_iff small eq).mp e
    obtain ⟨rfl,rfl⟩ := (run a p).mp l
    exact ⟨opt,by omega⟩

variable [DecidableEq K]

theorem from_numeric (det : C.Functional E) (small : k ≤ 256) (pos : 0 < k)
    (eq : E.n = k * dim n x y) (rate : Rate E.data.M E.Q u f)
    (h : ∀ A : X n x y K, Alt A → Complete A univ → First.isolated A →
      C.Laws E A (Complete A) entry read u α)
    {J : IntegerInput n x y K} (hj : IsSkew J) :
    Correct (stage (reserved C E k small)) J
      (23 + driverCost E.n (maxWeight J) (Entries.priceBound E entry read f α) +
        totalCost * inputSize n x y ^ 2) := by
  apply transfer hj
  intro A c ok
  exact solves_reserved det small pos eq (h A ok.alternating ok.all ok.zeroBlock) rate ok.bounded

end FastLDMI.Reduction.Physical
