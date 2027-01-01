import FastLDMI.Current.March

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Current
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Sift
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {ξ ξ' : State V W K} {p₀ : Piece V K}
variable {e : Entry V K} {l₀ l₁ l₂ : List (Entry V K)} {x₀ : Store V K} {H₀ : Finset V}


theorem march_ok (F : Layout T K v w E M a m β R)
    (q : Line fast M a D E C x J y l₀ z)
    (b : Hold M a D C E x ξ.2 t) (d : ξ.2.length+l₀.length ≤ R*M) :
    Maintains M a m β R D J E y ξ t l₀ z (march T v w E M a m fast ξ l₀) := by
  induction q generalizing ξ t with
  | gap k => exact on_gap b k .. 
  | one k => exact on_one F b k ((Nat.le_add_right ..).trans d)
  | join _ _ l r =>
    rw [List.length_append] at d
    have e := l b (by omega)
    refine on_append e ?_
    intro i k
    apply r k
    exact (Nat.add_le_add_right e.grows _).trans (by rwa [Nat.add_assoc])

def run (T : MM.Seed) (v : Axis V) (w : Axis W) (E : Finset V) (M a m : ℕ) (fast : Bool)
    (q : V → ℤ) (l : List (Entry V K)) (Z : Matrix V W K) := do
  let ξ ← Pulse.join Z ([] : List (Event V K))
  let ξ' ← march T v w E M a m fast ξ l
  finish T v w E M a m q ξ'

theorem run_time (T : MM.Seed) (v : Axis V) (w : Axis W) (E : Finset V)
    (M a m : ℕ) (fast : Bool) (q : V → ℤ) (l : List (Entry V K)) (Z : Matrix V W K) :
    let p := march T v w E M a m fast (Z,[]) l
    (run T v w E M a m fast q l Z).time =
      5 + (p.time + 1 + (finish T v w E M a m q p.val).time) := rfl

theorem run_val (T : MM.Seed) (v : Axis V) (w : Axis W) (E : Finset V)
    (M a m : ℕ) (fast : Bool) (q : V → ℤ) (l : List (Entry V K)) (Z : Matrix V W K) :
    (run T v w E M a m fast q l Z).val =
      (finish T v w E M a m q (march T v w E M a m fast (Z,[]) l).val).val := rfl


end
end FastLDMI.Current
