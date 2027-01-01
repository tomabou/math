import FastLDMI.Tier.Restore
import FastLDMI.Tier.Walk

/-!
# Returning to the ordinary chart at an empty directory

These conversions keep the same active arrays, decisions and prices.
An occurrence of the matrix of a pivot in the conclusions is only a
witness of the physical forest specification.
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


variable {Y : Bin (Axes T I) K} {u : Store (Axes T I) K}

theorem end_tail (a : Seat A r S.live S.price w P u.toBed M) (t : Cache P Y All u M)
    (empty : EmptyOn Y All) (v : Alt A) (sgn : S.Signed w r.saved)
    (p : Pivot A (target S.live r) S.mat) (sk : Alt S.mat) :
    Forest (plant S) All u (zBlock M) ∧ Matched S u.q := by
  have s := a.orient.restored (t.free empty) v (X := Matrix.of S.mat) p
  have y := t.restore empty (Readout.all s) sk
  have z : P.plain (Matrix.of S.mat) = plant S := by
    rw [Book.plain,a.input]
    simp [plant,ledger,show S.fee = _ from sgn]
  exact ⟨z ▸ y,a.price⟩

theorem provide_tail (a : Seat A r U p w P u.toBed M) (t : Cache P Y All u M)
    (empty : EmptyOn Y All) :
    ∃ X : Matrix (Axes T I) (Axes T I) K, Alt X ∧ Pivot A (target U r) X ∧
      Forest (plant (ledger X U p r w)) All u (zBlock M) ∧
      Matched (ledger X U p r w) u.q := by
  obtain ⟨X,k,v,s⟩ := a.orient.witness (t.free empty)
  have y := t.restore empty (Readout.all s) k
  have z : P.plain X = plant (ledger X U p r w) := by rw [Book.plain,a.input]; rfl
  exact ⟨X,k,v,z ▸ y,a.price⟩

theorem offset_zero (a : Seat A r U p w P u.toBed M) (t : Cache P Y All u M)
    (empty : EmptyOn Y All) : r.offset = 0 := by
  rw [← a.correct]
  exact sum_eq_zero fun i _ => (t.stored i trivial).unspent (fun _ _ => empty _ trivial)
    _ ⟨trivial,rfl⟩

end
end FastLDMI.Tier
