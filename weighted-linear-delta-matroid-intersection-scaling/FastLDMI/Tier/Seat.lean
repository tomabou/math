import FastLDMI.Tier.Lift
import FastLDMI.Tier.Terminals

/-!
# Linking stored coordinates with the numerical chart

Physical stage preconditions use the total graph with its saved
orientation. In particular the reference support of the current
chart does not occur in the definition.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor Scaling
noncomputable section

variable {T I G K V : Type} [Fintype T] [Fintype I] [Fintype G]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [Field K]
    {A : Mat (Axes T I) K} {F : Polar.Layout T I G K}
    {t U : Finset T} {o d : Finset I} {p : T → ℤ} {w b : I → ℤ}
    {r : Record I} {S : Chart T I K}
    {P : Book (Axes T I) K} {x : Bed (Axes T I) K} {M : Polar.Change (Axes T I) K}

def ledger (A : Mat (Axes T I) K) (U : Finset T) (p : T → ℤ) (r : Record I) (w : I → ℤ) :
    Chart T I K := ⟨A,U,change r.saved w,p⟩

structure Seat (A : Mat (Axes T I) K) (r : Record I) (U : Finset T) (p : T → ℤ) (w : I → ℤ)
    (P : Book (Axes T I) K) (x : Bed (Axes T I) K) (M : Polar.Change (Axes T I) K) :
    Prop where
  sheet : Sheet P All x M
  input : P.toInput = plant (ledger P.mat U p r w)
  seen : ∀ i ∈ r.visible, P.visible (inr (inl i))
  correct : (∑ i, P.offset i) = r.offset
  price : Matched (ledger A U p r w) x.q
  orient : Represents (slide x.B * M) (Matrix.of A) (target U r)

namespace Seat

variable (a : Seat A r U p w P x M)

def layout : Polar.Layout T I (Names x.m) K :=
  ⟨name x.m,a.sheet.ports,fun t => tables P x M (terms I t),x.q,x.B⟩

include a

theorem singles (t : Finset T) : Singles P.toInput (terms I t) := by
  rw [a.input]; exact Arbor.singles (ledger P.mat U p r w) t

theorem model : Model A a.layout r U p w := by
  refine ⟨?_,fun t _ => a.sheet.full (a.singles t),fun t _ => a.sheet.safe (a.singles t),
    ?_,fun t _ => a.sheet.commutes (a.singles t),?_,?_,?_,fun t _ => flip_twice _ _⟩
  · have s := a.singles U
    have f (i : T) (n : i ∈ U) := a.sheet.single trivial (s _ ((in_terms _).mpr n))
    exact ⟨Sum.inl_injective.injOn,f,fun i h j e =>
      a.sheet.isolated trivial (s _ ((in_terms _).mpr h)) trivial (e.trans (f i h).symm)⟩
  · intro t _
    change Represents (slide x.B * (assembly P x M (terms I t)).map) _ _
    rw [a.sheet.map]
    exact a.orient
  · intro t _ J
    change (assembly P x M (terms I t)).legal J ↔ _
    rw [a.sheet.equation]
    change P.toInput.paired id J ↔ _
    rw [a.input]; exact Arbor.paired ..
  · intro t _ d
    change (assembly P x M (terms I t)).fee _ = _
    rw [a.sheet.equation]
    change cost P.toInput.pay (axes ∅ d) - (∑ i, P.offset i) = _
    rw [a.input,a.correct,pair_fee]; rfl
  intro t u i h
  change flipPrice x.q (terms I t) (inl i) = _
  rw [flipPrice,if_pos ((in_terms _).mpr h),a.price _ (u h),neg_neg]; rfl

theorem covered : Covered a.layout r := by
  intro i
  change Covers (tables P x M (terms I ∅) i) _ (a.sheet.ports i) _
  rw [show terms I (∅ : Finset T) = ∅ by simp [terms]]
  apply (a.sheet.covered i).mono
  intro J _ q j n k s eq
  exact q _ n (by rw [eq]; exact a.seen _ s)

theorem lift : ∃ o, Numeric.realization A U o ∧ r.Fits w o :=
  a.model.lift a.covered

end Seat

end
end FastLDMI.Tier
