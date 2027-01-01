import FastLDMI.Audit.History.Roof

/-! # Identification with the physical forest read

The same input store, enumeration, branch tape, and returned canopy of
the execution determine the bounds. No extra family of prices is
selected by the proof.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Unroll Arbor Harvest Numeric
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} {X : Store (Axes T I) K}
  {x y : Stripe (Axes T I) K} {L M : Mat (Axes T I) K}
  {t : Event (Axes T I) K}

open Pulse Harvest.Code Redo
variable [DecidableEq K] {v : Axis (Axes T I)} {r : Axis I}
  {m n h j F : ℕ} {P : Entry.Canopy (Fin m) I K}

theorem output (size : Space v r m n h)
    (p : Alt S.mat) (f : Forest (plant S) All X L)
    (run : task v r m X P j) :
    let z := (unroll v X).val
    ∃ (w : Unroll.Path (plant S) ∅ z.2.get) (l : z.2.length + 2 ≤ m),
      w.x 0 = z.1 ∧ w.x z.2.length = stripe X ∧
        P = finished (Slot.ofBound l) w X.B := by
  obtain ⟨⟨M,u⟩,_,_⟩ := Unroll.verified v (nilPivot (P:=plant S) p X.q) f
  obtain ⟨w,a,_,e,z⟩ := u.path
  rw [← z] at f
  have l := (Nat.add_le_add_right (w.length e f) 2).trans size.extra
  refine ⟨w,l,a,e,?_⟩
  apply Option.some.inj
  refine run.1.symm.trans ?_
  unfold Harvest.Code.run issue
  simp only [bind_val,vector_val]
  change (Harvest.Code.release v r (unroll v X).val.2.get (unroll v X).val.1 X m).val = _
  rw [← a]
  unfold Harvest.Code.release
  refine (branch_yes l).1.trans ?_
  simp only [bind_val,ref_val,numbering_val]
  have g : paint w = X.q := by rw [paint,e]; rfl
  rw [← g,expand_val]

theorem recovered_read (size : Space v r m n h)
    (p : Alt S.mat) (f : Forest (plant S) All X L)
    (run : task v r m X P j) (fee : ∀ i, S.fee i ≤ (F : ℤ)) :
    Recovered S F X P := by
  obtain ⟨w,l,_,e,rfl⟩ := output size p f run
  exact recovered (Slot.ofBound l) w (bill (Slot.ofBound l) w X.B) e fee

end FastLDMI.Audit.History
