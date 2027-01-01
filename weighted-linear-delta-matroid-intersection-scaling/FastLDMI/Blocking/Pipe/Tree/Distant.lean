import FastLDMI.Blocking.Pipe.Tree.Idle

/-! Surviving rows avoid all selected groups and the physical pivot. -/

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

variable {c₀ : Fin N}

theorem avoids (m : c₀ ∈ domain (S \ P) (Tree.idle P ll)) :
    ∀ r ∈ P \ S, c₀ ∉ (owner ll r).via := by
  intro r t y
  have f := cert.members _ (cert.area t) y
  rcases mem_union.mp m with h|h
  · exact (mem_sdiff.mp f).2 (mem_sdiff.mp h).1
  obtain ⟨Y,w,q⟩ := label_iff.mp h
  obtain ⟨e,z,d⟩ := cert.cap w
  have a : c₀ ∈ (owner ll Y.cap).via := e.symm ▸ q
  exact d ((cert.separate_via (cert.cut.via t) z y a) ▸ t)

theorem safe (m : c₀ ∈ domain (S \ P) (Tree.idle P ll)) :
    rowAt S id (owner ll) c₀ ∉ pivotMask S P (casesOf ll) id u v i j := by
  rcases mem_union.mp m with h|h
  · rw [rowAt,if_pos (mem_sdiff.mp h).1]
    exact cert.safe_terminal h
  obtain ⟨Y,w,q⟩ := label_iff.mp h
  have z : Y.band ∈ bands ll := List.mem_map.mpr ⟨_,(mem_idle.mp w).1,rfl⟩
  rw [cert.via_row z q]
  exact (mem_sdiff.mp (cert.unpicked w (cert.member z).1.mem)).2

end Drawn

end
end FastLDMI.Blocking.Tree
