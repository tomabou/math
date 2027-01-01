import FastLDMI.Scant.Ink

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Scant
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable [DecidableEq K]

open Small.Code

def turn (v : Axis V) (w : Axis W) (C : Finset V) (b : Bool)
    (o : Event V K) (A : Matrix V W K) := do
  let l ← collect v C
  let h ← ref o.hub
  let f ← delta v b o
  sparse w l h f A

theorem turn_ok (v : Axis V) (w : Axis W) (t : Legal C o) (b : Bool) (A : Matrix V W K) :
    (turn v w C b o A).Ensures (fun B => Bᵀ = Aᵀ * Shear.add (move b o).1 (move b o).2)
      (22 + 47*v.len + 57*C.card + 20*w.len*count o) := by
  have e := sparse_limit v w t b A
  unfold listing at e
  refine ⟨?_,?_⟩
  · simp only [turn,bind_val,ref_val,delta_val]
    exact sparse_correct v w t b A
  simp only [turn,bind_time,ref_time,delta_val,ref_val]
  unfold count
  have u := collect_le v C
  have z := delta_time v b o
  omega

def taps (v : Axis V) (w : Axis W) (C : Finset V) (b : Bool)
    (r : List (Event V K)) (A : Matrix V W K) :=
  roll r ref A (turn v w C b)

theorem taps_ok (v : Axis V) (w : Axis W) (t : ListOK C r) (b : Bool) (A : Matrix V W K) :
    (taps v w C b r A).Ensures (fun B => Bᵀ = Aᵀ * product (r.map (move b)))
      (3 + r.length*(29+47*v.len+57*C.card)+20*w.len*mass r) := by
  induction r with
  | nil => simp [taps,roll,product,mass,Ensures]
  | cons o r ih =>
    obtain ⟨y,d⟩ := ih (fun _ a => t _ (.tail _ a))
    obtain ⟨k,h⟩ := turn_ok v w (t _ (.head _)) b (taps v w C b r A).val
    constructor
    · rw [List.map_cons,product,← Matrix.mul_assoc,← y]
      exact k
    change 4+1+1+(taps v w C b r A).time+1+
      (turn v w C b o (taps v w C b r A).val).time ≤ _
    rw [List.length_cons,Nat.succ_mul,show mass (o::r) = count o + mass r from rfl,
      mul_add (20*w.len)]
    omega

end
end FastLDMI.Scant
