import FastLDMI.Blocking.Pipe.Wide.Account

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

def issue (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K)
    (p : Result (Swift.Solution d D K)) : Result (Reply d D K) :=
  let y := enter x bal u
  let m := rounds x u p.value
  ⟨⟨y.value.cache,y.value.pages,y.value.live,p.value.color,p.value.choice⟩,
    callWith 3+y.cost+callWith 12+p.cost+fields 3+callWith 3+m.cost+
      fields 7+produce 5⟩

def Period (ω : Swift.Reader) (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K)
    (reply : Result (Reply d D K)) :=
  ∃ p, ω.run u (enter x bal u).value p ∧ reply = issue x bal u p

theorem Period.unique {r s : Result (Reply d D K)} (h : Swift.Available ω)
    (p : Period ω x bal u r) (q : Period ω x bal u s) : r=s := by
  obtain ⟨_,a,rfl⟩ := p
  obtain ⟨_,b,rfl⟩ := q
  rw [h.unique a b]

theorem expense (a : Covers x d k c t) (g : Feed u bal live k)
    (l : d.capacity*k*d.bulk ≤ c*d.trail)
    {y : Result (Swift.Solution d D K)} (p : Swift.Report u live y out) :
    (issue x bal u y).cost*d.bulk ≤ (chosen x bal u).cost*d.bulk+
      allowance d c (u.volume live out) := by
  have h : (issue x bal u y).cost ≤ (enter x bal u).cost +
      (rounds x u y.value).cost + y.cost + 100 := by simp only [issue];scalar_charges
  have s := rounds_time a g p
  have i := g.cost a
  have b := controller a g l p
  have f := (pickup a).trans (Nat.le_mul_of_pos_right _ (positive_trail bal))
  have v := Nat.mul_le_mul_right d.bulk h
  rw [add_mul,add_mul,add_mul] at v
  refine v.trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add i s) b)
    (Nat.mul_le_mul_left 100 f)).trans ?_)
  simp only [allowance,BandInput.volume,Fuel.demand]
  ring_nf
  omega


end
end FastLDMI.Blocking.Tree.Tier.Wide
