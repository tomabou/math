import FastLDMI.Blocking.Pipe.Tree.RebuildSpec

/-! All renewed fragments satisfy the physical survey tasks in the original band coordinates. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

def occupied (ll : List (Group N K)) (S P : Finset (Fin N)) (u v i j : Fin N) :=
  pivotMask S P (casesOf ll) id u v i j

def retained (R P : Finset (Fin N)) (ll : List (Group N K)) := awake R (idle P ll)

def livePart (F Z : Table N K) (S P : Finset (Fin N)) (ll : List (Group N K)) :=
  Active.survivors F Z S (domain S ll) P (domain (S \ P) (idle P ll)) \ (S \ P)

def Delivered (g : Fin N → Fin N) (A : Sq K N) (S P U : Finset (Fin N))
    (pkt : Physical.Packet K N) (ll rr : List (Group N K)) :=
  ∃ (res : Fin N → Finset (Fin N)) (parts : Fin N → List (Zone N K)),
    sites rr = ((demands P ll).map RequestArm.key).flatMap parts ∧
    (∀ m ∈ P \ S, Restore.Surveyed g (Patch.corrected A pkt) U (indexSites (owner ll) m)
      (Restore.wire A (indexSites (owner ll) m) (casesOf ll m)) (res m)) ∧
    (∀ m ∈ P \ S, March g (Patch.corrected A pkt) (res m) (parts m) ∅)

theorem Drawn.delivered (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (r : Fragments g A (occupied ll S P u v i j) pkt (demands P ll) rr) :
    Delivered g A S P (occupied ll S P u v i j) pkt ll rr := by
  obtain ⟨res,E,e,y⟩ := r
  refine ⟨res,E,e,?_,?_⟩
  · intro m h
    rw [← d.keys,List.mem_toFinset,List.mem_map] at h
    obtain ⟨a,t,rfl⟩ := h
    have v := (y a t).1
    rw [Restored,occupied,d.selected_eq a t] at v
    rw [indexSites,(d.demand a t).2.1]
    exact v
  intro m h
  rw [← d.keys,List.mem_toFinset,List.mem_map] at h
  obtain ⟨a,t,rfl⟩ := h
  exact (y _ t).2

end
end FastLDMI.Blocking.Tree
