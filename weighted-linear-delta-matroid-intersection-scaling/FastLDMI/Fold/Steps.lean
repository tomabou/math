import FastLDMI.Fold.Schedule

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Fold
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Scant Peel Thaw
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable {E : Fin k → Event V K} {N : ℕ → Matrix V V K} {X : Matrix V V K}
open Replay
variable {Q : Input V K} {a₀ : Action V K} {Y Z₀ : Stripe V K}
  {a₁ : Fin k → Action V K} {w₁ : Unroll.Path P D s}
variable {π : ℕ → V → ℤ} {J₀ : Store V K}
open Replay.Code

def states (v : Axis V) (Y : Stripe V K) (s : Fin k → Event V K) (g : Fin k → Action V K)
    (X : Matrix V V K) (t : ℕ) :=
  (steps Y (Replay.Code.perform v s g X) (min t k) (min_le_right ..)).val

def expose (v : Axis V) (Y : Stripe V K) (s : Fin k → Event V K) (g : Fin k → Action V K)
    (X : Matrix V V K) :=
  fun a => make (s a) (g a) (states v Y s g X a.val) X

theorem start_states : states v Y s a₁ X 0 = Y := by simp only [states,Nat.min_eq_left (Nat.zero_le _)];rfl

theorem next_state (a : Fin k) :
    states v Y s a₁ X (a.val+1) = install (s a) (a₁ a) (states v Y s a₁ X a) X := by
  simp only [states,min_eq_left a.isLt.le,min_eq_left (show a.val + 1 ≤ k from a.isLt),
    steps_succ _ _ a,Replay.Code.perform,bind_val,Pulse.read,write_val]

theorem run_val :
    (Replay.Code.run v s a₁ Y X).val = snapshot (states v Y s a₁ X k) X := by
  simp only [Replay.Code.run,bind_val,render_val,states,min_self]

abbrev sheet (s : Fin k → Event V K) (g : Fin k → Action V K)
    (π : ℕ → V → ℤ) (N : ℕ → Matrix V V K) (Q : Input V K) :=
  trace (labels s g π) N (-Q.mat) 0

namespace Schedule
variable (h : Schedule w₁ Q a₁ π N)
include h

theorem paired (v : Axis V) (e : t ≤ k) :
    let y := states v (Response.began w₁ Q) s a₁ (sheet s a₁ π N Q) t
    Match P Q D (w₁.x t) y (w₁.L t) (N t) ∧ y.q = π t := by
  induction t with
  | zero =>
    simp only [start_states,h.start,h.base]
    exact ⟨(Response.leaves w₁ h.sw).start,trivial⟩
  | succ t ih =>
    let a : Fin k := ⟨t,e⟩
    obtain ⟨d,r⟩ := ih (by omega)
    have z := h.action a
    rw [← r] at z
    dsimp only
    rw [next_state a,h.change a,h.price a,← r]
    exact ⟨Clip.extend h.sw d (w₁.step a) z (h.contact a),rfl⟩

theorem top (v : Axis V) (e : w₁.x k = stripe J₀) :
    Assembled P Q D J₀.toBed
      (Replay.Code.run v s a₁ (Response.began w₁ Q) (sheet s a₁ π N Q)).val (w₁.L k) (N k) := by
  have u := (h.paired v le_rfl).1
  have d := h.final
  rw [e] at u d
  rw [run_val]
  exact assembled u d

end Schedule

end
end FastLDMI.Fold
