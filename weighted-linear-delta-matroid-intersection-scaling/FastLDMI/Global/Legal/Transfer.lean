import FastLDMI.Global.Legal.Digits

/-! # Arbitrary input transfer for the licensed dispatcher -/

namespace FastLDMI.Reduction.Physical
open Finset Scaling Numeric Numeric.Entry Numeric.Dispatch
open LDMI (inputSize Alt)
noncomputable section

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1200000

variable {K S : Type} {n x y m : ℕ} [Field K] [DecidableEq K]
    {C : StorageOps m (labels n x y) K S} {E : ChartEngine m (labels n x y) K S}
    {P : Dynamic.Cache (Entry.Code.width m (labels n x y)) m S}
    {u f α build extract query k W : ℕ}

theorem solves_licensed (s : C.Licensed E P u α build extract query)
    (h : 0 < m) (small : k ≤ 256) (pos : 0 < k) (eq : E.n = k * dim n x y)
    (rate : Rate E.data.M E.Q u f) {A : X n x y K}
    (alt : Alt A) (all : Complete A univ) (z : First.isolated A)
    {c : Costs n x y} (hc : ∀ i, (c i).natAbs ≤ sourceBound (dim n x y) W) :
    Solves (reserved (n:=n) (x:=x) (y:=y) (C.entries h) E k small) A c
      (23 + driverCost E.n W (stageCost E.n E.data.M f (7*α) build extract query)) := by
  have fits : ∀ i, (c i).natAbs ≤ sourceBound E.n W := by
    intro i
    exact (hc i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      rw [eq]
      simpa using Nat.mul_le_mul_right (dim n x y) pos)) _)
  obtain ⟨v,r,run,opt,cost⟩ := s.optimize h rate A alt ⟨_,all⟩ z c fits
  change r ≤ driverCost E.n W (stageCost E.n E.data.M f (7*α) build extract query) at cost
  constructor
  · refine ⟨(v,22+r+1),(reserved_iff (C:=C.entries h) small eq).mpr ⟨r,(run v r).mpr ⟨rfl,rfl⟩,rfl⟩,?_⟩
    rintro ⟨a,s⟩ e
    obtain ⟨p,l,z⟩ := (reserved_iff (C:=C.entries h) small eq).mp e
    obtain ⟨first,second⟩ := (run a p).mp l
    exact Prod.ext first (by simpa [second] using z)
  · intro a s e
    obtain ⟨p,l,z⟩ := (reserved_iff (C:=C.entries h) small eq).mp e
    obtain ⟨rfl,rfl⟩ := (run a p).mp l
    exact ⟨opt,by omega⟩

theorem licensed (s : C.Licensed E P u α build extract query)
    (h : 0 < m) (small : k ≤ 256) (pos : 0 < k) (eq : E.n = k * dim n x y)
    (rate : Rate E.data.M E.Q u f)
    {J : IntegerInput n x y K} (hj : IsSkew J) :
    Correct (runStorage C E h k small) J
      (totalBound (inputSize n x y) (maxWeight J) E.n E.data.M f (7*α) build extract query) := by
  apply transfer hj
  intro A c ok
  exact solves_licensed s h small pos eq rate ok.alternating ok.all ok.zeroBlock ok.bounded

end
end FastLDMI.Reduction.Physical
