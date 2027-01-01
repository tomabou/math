import FastLDMI.Blocking.Pipe.Tree.Contact

/-! The unmasked row formula used by the principal pivot update. -/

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

theorem rowAt (d : u ∈ domain S ll) :
    (s u).row.site = Route.rowAt S id (owner ll) u := by
  rcases mem_union.mp d with m|m
  · rw [cert.active.source u m,Route.rowAt,if_pos m];rfl
  obtain ⟨X,x,j⟩ := label_iff.mp m
  obtain ⟨t,_,h⟩ := cert.row x
  rw [(h _ j).1,Route.rowAt,if_neg (cert.low x (TF.Band.mem j)),
    cert.placed.owner_eq cert.le x (TF.Band.mem j)]
  rfl

theorem physical (x : X ∈ ll) (i : u ∈ X.band.via)
    (y : Y ∈ ll) (j : v ∈ Y.band.via) (d : X ≠ Y)
    (m : Interactions (sheetRaw s z₀) S A ll)
    (h : March g A T (sites ll) R) (z : Stock g A B k p z₀ ll) :
    sheetRaw s z₀ u v = A Y.site.pivot ⬝ᵥ X.vector u := by
  rw [m.site _ x _ (TF.Band.mem i) _ y _ j]
  split
  · rfl
  next n =>
    apply Eq.symm
    apply cert.placed.no_later cert.le h z x i y
    rcases cert.placed.compare x y with e|e|e
    · contradiction
    · exact Nat.succ_lt_succ (X.positive.trans_le e)
    exact (n (Nat.succ_lt_succ (Y.positive.trans_le e))).elim

theorem entry (x : X ∈ ll) (i : u ∈ X.band.via) (j : v ∈ domain S ll)
    (m : Interactions (sheetRaw s z₀) S A ll)
    (h : March g A T (sites ll) R) (z : Stock g A B k p z₀ ll) :
    sheetRaw s z₀ u v = Route.link A S id (owner ll) X.band (tint ll u) v := by
  rw [Route.link,cert.placed.tint_eq cert.le x (TF.Band.mem i)]
  split
  · next a =>
      rw [m.site _ x _ (TF.Band.mem i) _ x _ a,if_neg (lt_irrefl _)]
  next n =>
    rcases mem_union.mp j with y|y
    · rw [Route.rowAt,if_pos y];exact m.source _ x _ (TF.Band.mem i) _ y
    obtain ⟨Y,y,a⟩ := label_iff.mp y
    rw [Route.rowAt,if_neg (cert.low y (TF.Band.mem a)),
      cert.placed.owner_eq cert.le y (TF.Band.mem a)]
    exact cert.physical x i y a (fun e => n (e.symm ▸ a)) m h z

end Scene

end
end FastLDMI.Blocking.Tree
