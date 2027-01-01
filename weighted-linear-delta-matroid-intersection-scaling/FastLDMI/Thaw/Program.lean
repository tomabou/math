import FastLDMI.Thaw.Order
import FastLDMI.Thaw.Head

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable [DecidableEq K]

def descend (T : MM.Seed) (v : Axis V) (loop : List (Item V K) → Matrix V V K →
    Pulse (Matrix V V K)) (xs : List (Item V K)) (j : Item V K) (A : Matrix V V K) := do
  let z ← sift j xs
  let r ← fst z
  let y ← snd z
  let a ← fst j
  let o ← snd j
  let C ← ref o.scope
  let B ← chain T v a C r A
  loop y B

def sweep (T : MM.Seed) (v : Axis V) :
    ℕ → List (Item V K) → Matrix V V K → Pulse (Matrix V V K)
  | 0, _, A => ref A
  | t+1, xs, A =>
    inspect xs (fun _ => ref A) fun j _ => descend T v (sweep T v t) xs j A

theorem sweep_step (T : MM.Seed) (v : Axis V)
    (t : ℕ) (xs : List (Item V K)) (j : Item V K) (A : Matrix V V K) :
    (sweep T v (t+1) (j::xs) A).val = (descend T v (sweep T v t) (j::xs) j A).val ∧
    (sweep T v (t+1) (j::xs) A).time = 4+(descend T v (sweep T v t) (j::xs) j A).time :=
  ⟨rfl,rfl⟩

def fee (M β R : ℕ) (s : Fin k → Event V K) (J : Finset (Fin k)) :=
  4 + 700*M^2*J.card + 6000*β*R^2*M^2*credit s J

theorem cover (F : Setup T K v v M β R) (w₀ : Unroll.Path P U s) (t : Latest J u)
    (j : J.card ≤ M^2) :
    4 + (3 + J.card*57 + 1 + (2+1+(2+1+(2+1+(2+1+(2+
      (rate M β R (s u).scope.card (part s J u).card+1+
        fee M β R s (J \ part s J u)))))))) ≤ fee M β R s J := by
  have d : part s J u ⊆ J := filter_subset ..
  have y := Nat.mul_le_mul_left (6000*β*R^2*M^2) (drop_credit w₀ t)
  have c := congrArg (M^2 * ·) (card_sdiff_add_card_eq_card d)
  have e := Nat.mul_le_mul_left (M^2) (drop_card w₀ t)
  have r : 1 ≤ M^2 := one_le_pow₀ F.side
  unfold rate fee
  linarith only [y,c,e,j,r]

end
end FastLDMI.Thaw
