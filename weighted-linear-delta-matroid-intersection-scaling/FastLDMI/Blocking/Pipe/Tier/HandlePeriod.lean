import FastLDMI.Blocking.Pipe.Tier.HandleStorage
import FastLDMI.Blocking.Pipe.Wide.Certified

/-! Charge the tables supplied during the actual online search exactly once. -/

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


/-- Consume the result of the session together with its numeric trace. -/
def receivedReply (y : Result (Prepared d D K)) (p : Result (Swift.Solution d D K))
    (m : Result (List (Numeric.Table d.capacity K))) : Result (Reply d D K) :=
  ⟨⟨y.value.cache,y.value.pages,y.value.live,p.value.color,p.value.choice⟩,
    callWith 3+y.cost+callWith 12+p.cost+fields 3+callWith 3+m.cost+
      fields 7+produce 5⟩

def ServedPeriod (x : Tools) (bal : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (u : BandInput d V W D K)
    (v : Swift.Face d D K) (y : Result (Reply d D K)) :=
  ∃ p m, v.Stored bal short (service x u) p m ∧ y = receivedReply (enter x bal u) p m

theorem ServedPeriod.unique {short : d.levels*d.levels ≤ d.side} {v : Swift.Face d D K}
    {y y' : Result (Reply d D K)} (p : ServedPeriod x bal short u v y)
    (q : ServedPeriod x bal short u v y') : y = y' := by
  obtain ⟨_,_,e,rfl⟩ := p
  obtain ⟨_,_,f,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := e.unique f
  rfl

theorem served_iff (a : Covers x d k c t) (e : u.table.pending.length ≤ k)
    (f : Swift.Ready u (enter x bal u).value)
    (A : Index d → Index d → K) (j : (Swift.visible f).Agrees A)
    (y : Result (Reply d D K)) :
    ServedPeriod x bal a.sparse u {Swift.visible f with diag := A} y ↔
      Period Swift.physicalReader x bal u y := by
  constructor
  · rintro ⟨p,m,s,rfl⟩
    obtain ⟨h,rfl,_⟩ := ((Swift.storage_exact (valid a e) rfl rfl bal a.sparse f A j).2 p m).mp s
    exact ⟨p,h,rfl⟩
  · rintro ⟨p,h,rfl⟩
    have g := Swift.physicalReader_tagged h (valid a e) rfl rfl bal a.sparse f A j
    exact ⟨p,_,Swift.Face.stored_iff.mpr g,rfl⟩

theorem served_certified (v : Archive.Arrival m₀ c₀ u) (g : Archive.Ready m₀ bal c₀)
    (a : Covers x d k c t) (l : d.capacity*k*d.bulk ≤ c*d.trail)
    (e : u.table.pending.length ≤ k) (b : Wall.height m₀.cache 0) :
    let face := Swift.visible ((admitted v g a e b).ready a)
    ∃! y, ServedPeriod x bal a.sparse u face y ∧
      ∃ out, Certified x bal c t u (Archive.current u) y out := by
  have f := (admitted v g a e b).ready a
  obtain ⟨y,p,h⟩ := period Swift.physicalReader_ok v g a l e b
  have r : ServedPeriod x bal a.sparse u (Swift.visible f) y :=
    (served_iff a e f (Swift.visible f).diag (by intro _ _ _ _ _;rfl) y).mpr p
  exact ⟨y,⟨r,h⟩,fun _ z => z.1.unique r⟩

end
end FastLDMI.Blocking.Tree.Tier.Wide
