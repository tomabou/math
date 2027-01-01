import FastLDMI.Current.Transition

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


theorem overhead (F : Layout T K v w E M a m β R)
    (e : M^2 + M^2 * G.card + t ≤ z) :
    5000*(v.len+1)+60*G.card*w.len ≤ price β R * z := by
  have p := F.rows_le (G:=G) le_rfl
  have a₀ := Nat.mul_le_mul F.multiplier e
  linarith only [F.base,F.square,a₀,p,Nat.zero_le t,Nat.zero_le (M^2 * G.card)]

theorem overhead' (F : Layout T K v w E M a m β R) (e : M^2 ≤ z) :
    5000*(v.len+1) ≤ price β R * z := by
  have a₀ := Nat.mul_le_mul F.multiplier e
  linarith only [F.base,F.square,a₀]

theorem prefund (F : Layout T K v w E M a m β R) (s : G.card ≤ a) :
    20*G.card*w.len ≤ price β R * fund M a m := by
  have p := Nat.mul_le_mul_right (fund M a m) F.multiplier
  linarith only [p,F.work s,Nat.zero_le (fund M a m)]

theorem direct (F : Layout T K v w E M a m β R)
    (h : 3*a ≤ 4*C.card) (e : M^2 + M^2 * C.card ≤ z) :
    price β R * (3*fund M a m) ≤ 6*price β R * z := by
  have u : 3*fund M a m ≤ 6*z := by
    unfold fund
    have l : 3*min a m ≤ 4*C.card := (Nat.mul_le_mul_left 3 (min_le_left ..)).trans h
    linarith only [Nat.mul_le_mul_left (M^2) l,e,Nat.zero_le (M^2),Nat.zero_le (M^2*C.card)]
  linarith only [Nat.mul_le_mul_left (price β R) u]

theorem opening (F : Layout T K v w E M a m β R) (h : M^2+t ≤ z) (o : Event V K) :
    price β R * quota M a m t [o] + price β R * fund M a m ≤
    price β R * quota M a m 0 ([] : List (Event V K)) + price β R * z := by
  simp only [quota,List.length_cons,List.length_nil,zero_add,mul_one]
  linarith only [Nat.mul_le_mul_left (price β R) h]

theorem extending (h : M^2+t ≤ z) (o o' : Event V K) (ζ : Option (Event V K))
    (ρ : List (Event V K)) (u a m β R : ℕ) :
    price β R * quota M a m (u+t) (o::Tower.append ζ o' ρ) ≤
    price β R * quota M a m u (o'::ρ) + price β R * z := by
  have k : (Tower.append ζ o' ρ).length ≤ (o'::ρ).length := by
    cases ζ <;> simp [Tower.append]
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  rw [quota,quota,List.length_cons (a:=o),Nat.mul_succ]
  have := Nat.mul_le_mul_left (M^2) k
  omega


end
end FastLDMI.Current
