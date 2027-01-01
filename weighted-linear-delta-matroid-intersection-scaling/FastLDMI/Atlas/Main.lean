import FastLDMI.Atlas.Send

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Atlas
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N G H Z X Y : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
open Pulse Rise Crest
variable {R β c : ℕ} {v : Axis V} {T : MM.Seed} {r : List (Event V K)}
   {F : V → V → Pulse K} {U : Type} [Fintype U] [DecidableEq U] {e : U → V}
   {x₀ y₀ : Matrix V V K × Matrix V V K}
   {l₀ : List (Current.Entry V K)} {fast : Bool} {J : Finset V}
variable [DecidableEq K]

variable {p₀ : Engine V K}
open Rack Redo
variable {g : Guide V} {I : Finset V}


theorem transfer_ok (F₀ : Current.Layout T K v v E M a (M^2) β R)
    {C₀ : Finset V}
    (q : Current.Line true M a D E C₀ x J y l₀ z) (d : l₀.length ≤ R*M)
    (X : Ink V K) (k : J ⊆ C) :
    (transfer T v E M a y.q l₀ X J C).Ensures
      (fun Y => Y = portion v J C (Current.applyAll l₀) X)
      (10*Current.stepFee β R (M^2*(C.card-J.card+1)+z)) := by
  let t := Current.stepFee β R (M^2*(C.card-J.card+1)+z)
  have p := send_ok F₀ q d X.1 (C\J)
  rw [card_sdiff_of_subset k] at p
  have b := send_ok F₀ q d X.2 (deck v J C)
  have r : 4 * Current.stepFee β R (M^2*((deck v J C).card+1)+z) ≤ 4*t :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (deck_le v J C) _)) _))
  have i := b.mono r
  have a : 5000*(v.len+1) ≤ t := by
    have g : M^2 ≤ M^2*(C.card-J.card+1)+z :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right ..)
    unfold t Current.stepFee
    linarith only [Current.overhead' F₀ g,Nat.zero_le v.len]
  unfold transfer
  refine Ensures.mono (n:=4+v.len*19+1+(120*(v.len+1)+1+(2+1+(2+1+(4*t+1+(4*t+1+4)))))) ?_
    (by change _ ≤ 10*t;omega)
  apply Pulse.fixed (Sift.rest_val ..) (Sift.rest_le ..)
  apply Pulse.fixed (interval_val ..) (interval_le ..)
  apply after_time (n:=2) le_rfl
  apply after_time (n:=2) le_rfl
  apply p.then_do
  rintro _ rfl
  apply i.then_do
  rintro _ rfl
  exact ⟨rfl,le_rfl⟩


end
end FastLDMI.Atlas
