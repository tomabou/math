import FastLDMI.Blocking.Pipe.Tree.LiveMask

/-! The retained stack exactly matches the chronological list of physically live groups. -/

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

namespace Drawn
variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  (cert : Drawn g A S ll X u v F l₀ r₀ P i j)
include cert

variable {Z : Table N K}

theorem open_iff (h : Y ∈ ll)
    (e : R = Active.survivors F Z S (domain S ll) P
      (domain (S \ P) (Tree.idle P ll)) \ (S \ P)) :
    Y.cap ∈ openKeys F Z S (domain S ll) P (owner ll) (bands ll) ↔
      Y ∈ awake R (Tree.idle P ll) := by
  rw [cert.open_cap h,awake_iff]
  exact and_congr_right fun y =>
    exists_congr fun _ => and_congr_right fun i => (cert.hit_iff y i e).symm

theorem awaken
    (e : R = Active.survivors F Z S (domain S ll) P
      (domain (S \ P) (Tree.idle P ll)) \ (S \ P)) :
    bands (awake R (Tree.idle P ll)) =
      remain F Z S (domain S ll) P (owner ll) (bands ll) := by
  classical
  rw [bands,remain,bands,List.filter_map,awake,Tree.idle,List.filter_filter]
  apply congrArg (List.map Group.band)
  apply List.filter_congr
  intro Y h
  have z := cert.open_iff h e
  rw [awake,Tree.idle,List.filter_filter,List.mem_filter] at z
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq]
  change _ ↔ Y.cap ∈ _
  rw [and_iff_right h] at z
  exact z.symm

theorem awakened_zone
    (e : R = Active.survivors F Z S (domain S ll) P
      (domain (S \ P) (Tree.idle P ll)) \ (S \ P)) :
    zones (awake R (Tree.idle P ll)) =
      Restore.keep (indexSites (owner ll)) (openKeys F Z S (domain S ll) P (owner ll) (bands ll)) := by
  rw [← region_bands,cert.awaken e,cert.zone]

end Drawn

end
end FastLDMI.Blocking.Tree
