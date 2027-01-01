import FastLDMI.Blocking.Pipe.Tree.Duplicated

/-! All non-diagonal owner interactions update as the physical pivot. -/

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

variable {Z : Table N K} {a c : Fin N}

theorem Drawn.external (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (e : Route.Dual F S P l₀ r₀ Z)
    (l : Live F Z S (domain S ll) P a) (m : a ∈ domain (S \ P) (idle P ll))
    (w : Y ∈ idle P ll) (r : c ∈ Y.band.via) (n : a ∉ Y.band.via)
    (o : Alt B) (z : Pivot A (pivotMask S P (casesOf ll) id u v i j) B) :
    Z a ⬝ᵥ F c = B (rowAt S id (owner ll) a) ⬝ᵥ tint ll c := by
  obtain ⟨k,t,q⟩ := d.cap w
  have h := d.project o z
  obtain ⟨y,v⟩ := h.project (Star.unitVec K (rowAt S id (owner ll) a)) (fun i u => by
    have e : i ≠ rowAt S id (owner ll) a := fun e => d.safe m (e ▸ u)
    simp [e])
  exact d.new_entry h e l (d.avoids m) v t q (by rw [k];exact n) (by rw [k];exact r)

theorem Drawn.idle_support (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (a : Y ∈ idle P ll) : Y.band.via ⊆ domain S ll \ S :=
  d.members _ (List.mem_map.mpr ⟨_,(mem_idle.mp a).1,rfl⟩)

end
end FastLDMI.Blocking.Tree
