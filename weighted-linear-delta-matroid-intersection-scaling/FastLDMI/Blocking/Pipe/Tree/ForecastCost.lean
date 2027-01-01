import FastLDMI.Blocking.Pipe.Tree.Pace

/-! Costs of the deterministic growth and leaf branches. -/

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

theorem grow_time (f : Expanded axis g A B k p q b X.site.zone z₀ rr z₁ t) (ll : List (Group N K))
    (e : X.size = X.site.zone.card) :
    growWork ll rr t ≤ costRate k N * X.size := by
  have w := (pushAll_eq ll rr).2
  have a := mass_length rr
  rw [f.total,← e] at a
  have x := f.time
  rw [← e] at x
  have l : 1 ≤ X.size := Nat.succ_pos _
  have h : expense k * (N+1) ≤ expense k * (N+1) * X.size :=
    Nat.le_mul_of_pos_right _ l
  unfold costRate
  suffices t + 40*rr.length + 250 ≤ 3*(expense k+500)*(N+1)*X.size by
    unfold growWork inspectStack
    scalar_charges
  ring_nf at h x ⊢
  omega

theorem forecast_prices (k N : ℕ) :
    readNode 0+produce 2 ≤ costRate k N ∧ endWork 2 ≤ costRate k N ∧ askWork ≤ costRate k N * 2 := by
  have a : 1500 ≤ costRate k N := by unfold costRate;ring_nf;omega
  exact ⟨(show _ ≤ 1500 by decide).trans a,(show _ ≤ 1500 by decide).trans a,
    (show _ ≤ 1500*2 by decide).trans (Nat.mul_le_mul_right 2 a)⟩

structure Projected (axis : Axis (Fin N)) (g : Fin N → Fin N) (A B : Sq K N)
    (k p q quota acc : ℕ) (S : Finset (Fin N)) (ll : List (Group N K)) (b : ℕ)
    (z₀ : Physical N K) (f : Forecast N K) (t : ℕ) : Prop where
  run : Project axis g B k quota acc ⟨ll,b,z₀⟩ f t
  agenda : Agenda g A B k p q S ll b z₀ f
  pace : Pace quota acc ll b f
  cost : t ≤ costRate k N * (f.finish.date-b+1)

end
end FastLDMI.Blocking.Tree
