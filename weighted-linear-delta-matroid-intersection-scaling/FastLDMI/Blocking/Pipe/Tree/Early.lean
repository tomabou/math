import FastLDMI.Blocking.Pipe.Tree.Suffix

/-! The earlier-row case is evaluated by the current table. -/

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

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

namespace Scene
variable (cert : Scene s S ll b n items p)
include cert

theorem starts (m : u ∈ domain S ll) : (s u).row.start ≤ u.val := by
  rcases mem_union.mp m with j|j
  · rw [cert.active.source _ j];exact Nat.zero_le _
  obtain ⟨X,x,a⟩ := label_iff.mp j
  obtain ⟨d,_,q⟩ := cert.row x
  rw [(q _ a).1]
  exact ((Group.via (cert.limit x) _).mp a).1

theorem earlier_value (x : X ∈ ll) (t : u ∈ X.band.via) (h : v ∈ domain S ll)
    (e : v.val < X.stamp) (z : X.Stored z₀) (r : z₀.Represents A) :
    sheetRaw s z₀ u v = A (Route.rowAt S id (owner ll) v) ⬝ᵥ tint ll u := by
  have v₀ := TF.Band.mem t
  rw [sheet_apply,cert.column x v₀,if_pos,cert.rowAt h,cert.placed.tint_eq cert.le x v₀]
  · exact Group.through z r v₀
  exact ⟨(cert.starts h).trans_lt e,
    X.stamp_le.trans ((cert.placed.limits _ x).2.trans (cert.timeAt _ h).2)⟩

end Scene

end
end FastLDMI.Blocking.Tree
