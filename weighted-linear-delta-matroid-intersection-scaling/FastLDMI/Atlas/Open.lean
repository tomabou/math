import FastLDMI.Atlas.Batch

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


def lower (T : MM.Seed) (v : Axis V) (E : Finset V) (M a : ℕ)
    (q : V → ℤ) (r : List (Event V K)) (X : Ink V K) :=
  batch v E (Ridge.execute T v v E M a (M^2) false r q) X

theorem lower_ok (F : Current.Layout T K v v E M a (M^2) β R)
    (s : Ridge.Stack E r q (heat (r.map snap))) (d : r.length ≤ R*M)
    (g : r.length ≤ a) (u : ∀ p, heat (r.map snap) p ≤ R+2*t/M^3)
    (X : Ink V K) :
    (lower T v E M a q r X).Ensures (fun Y => Y = move (Ridge.action false r) X)
      (10*Current.stepFee β R (M^2*a+t)) := by
  have d₀ : E.Nonempty := card_pos.mp (F.size.symm ▸ F.fixed)
  have h := batch_ok (stays_list s.ok) F.base F.shape.side d₀
    (Ridge.execute_ok F.toFrame d s u false) X
  refine h.mono ?_
  have c := F.clear_cost r t
  rw [Current.fund,min_eq_left F.shape.back] at c
  rw [F.size]
  have p := Nat.mul_le_mul_right (M^2*a) F.multiplier
  have j := Nat.mul_le_mul_left (Current.price β R * M^2) F.fixed
  have l := Nat.mul_le_mul_left (Current.price β R * M^2) g
  unfold Current.stepFee
  linarith only [c,p,j,l,Nat.zero_le (M^2*a),Nat.zero_le (Current.price β R*t)]


end
end FastLDMI.Atlas
