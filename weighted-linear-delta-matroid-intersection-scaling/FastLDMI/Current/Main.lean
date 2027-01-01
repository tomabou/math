import FastLDMI.Current.Verify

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


theorem run_ok (F : Layout T K v w E M a m β R)
    (q : Line fast M a D E C x J y l₀ z) (d : l₀.length ≤ R*M) (Z : Matrix V W K) :
    (run T v w E M a m fast y.q l₀ Z).Ensures (fun Y => Yᵀ = Zᵀ * applyAll l₀)
      (stepFee β R (fund M a m + z)) := by
  have e : ([] : List (Event V K)).length + l₀.length ≤ R*M := by simpa using d
  have t := march_ok F q (ξ:=(Z,[])) .empty e
  obtain ⟨b,h,k⟩ := t.paid
  have w₀ := finish_ok F h (t.grows.trans e)
  constructor
  · rw [run_val]
    exact w₀.1.trans (t.agrees.trans (by rw [value_nil]))
  have u := w₀.2
  have b : M^2 ≤ fund M a m := Nat.le_mul_of_pos_right _ (by omega)
  have p := Nat.mul_le_mul F.multiplier (F.square.trans b)
  rw [run_time]
  change _ + price β R * _ ≤ 3 + price β R * (3*fund M a m) + stepFee β R z at k
  unfold stepFee at k ⊢
  linarith only [p,k,u]


end
end FastLDMI.Current
