import FastLDMI.Blocking.Pipe.Tier.PrimeExact

/-! Exact replacement of the period by the concrete installed reader. -/

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

def SeededPeriod (x : Tools) (bal : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (u : BandInput d V W D K)
    (v : Swift.Face d D K) (y : Result (Reply d D K)) :=
  ∃ p m, v.Seeded bal short (service x u) p m ∧ y = receivedReply (enter x bal u) p m

theorem SeededPeriod.unique {short : d.levels*d.levels ≤ d.side} {v : Swift.Face d D K}
    {y y' : Result (Reply d D K)} (p : SeededPeriod x bal short u v y)
    (q : SeededPeriod x bal short u v y') : y = y' := by
  obtain ⟨_,_,e,rfl⟩ := p
  obtain ⟨_,_,f,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := e.unique f
  rfl


theorem seeded_period {short : d.levels*d.levels ≤ d.side} {v : Swift.Face d D K}
    {y : Result (Reply d D K)} :
    SeededPeriod x bal short u v y ↔ ServedPeriod x bal short u v y := by
  simp only [SeededPeriod,ServedPeriod,Swift.Face.seeded_iff]

theorem seeded_period_iff (a : Covers x d k c t) (e : u.table.pending.length ≤ k)
    (f : Swift.Ready u (enter x bal u).value)
    (A : Index d → Index d → K) (j : (Swift.visible f).Agrees A)
    (y : Result (Reply d D K)) :
    SeededPeriod x bal a.sparse u {Swift.visible f with diag := A} y ↔
      Period Swift.physicalReader x bal u y :=
  seeded_period.trans (served_iff a e f A j y)

theorem seeded_period_certified (v : Archive.Arrival m₀ c₀ u) (g : Archive.Ready m₀ bal c₀)
    (a : Covers x d k c t) (l : d.capacity*k*d.bulk ≤ c*d.trail)
    (e : u.table.pending.length ≤ k) (b : Wall.height m₀.cache 0) :
    let face := Swift.visible ((admitted v g a e b).ready a)
    ∃! y, SeededPeriod x bal a.sparse u face y ∧
      ∃ out, Certified x bal c t u (Archive.current u) y out := by
  simp only [seeded_period]
  exact served_certified v g a l e b

end
end FastLDMI.Blocking.Tree.Tier.Wide

