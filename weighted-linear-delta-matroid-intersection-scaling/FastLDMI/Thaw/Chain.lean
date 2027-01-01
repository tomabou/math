import FastLDMI.Thaw.Base
import FastLDMI.Thaw.Tape
import FastLDMI.Thaw.Bound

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


theorem chain_val (F : Setup T K v v M β R) (y : 0 < C.card) (t : ListOK C r)
    (A : Matrix V V K) : (chain T v C.card C r A).val = lower r A := by
  have h := span_le y (F.all C)
  have f := F.fuel.use (span C.card) (Nat.succ_pos _) (Nat.pow_le_pow_left h 2)
  have x := pending_ok v A t.rev
  rw [List.reverse_reverse] at x

  have a := finish f (span_size _) v A _ _ x (fun _ _ => lower_off t A)
  unfold chain
  exact post (dim_val C.card) (post (extract_val v A r) a)


end
end FastLDMI.Thaw
