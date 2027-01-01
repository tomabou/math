import FastLDMI.Fold.Trim
import FastLDMI.Canopy.Main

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
namespace Schedule
variable (h : Schedule w₁ Q a₁ π N) (v₁ : Axis V) (φ : PivotAt P Q J₀.q D)
  (f₀ : Forest P All J₀ (w₁.L k)) (e : w₁.x k = stripe J₀)
local notation "book" => (sheet s a₁ π N Q)
local notation "seed" => (Response.began w₁ Q)
local notation "rows" => (states v₁ seed s a₁ book)
local notation "entries" => (expose v₁ seed s a₁ book)
include h

theorem towards {t : Fin k} (b : Valid Q ∅ (rows (t.val+1)) (N (t.val+1))) :
    Valid Q ∅ (rows t) (N t) ∧ Step Q ∅ (rows t) (N t) (entries t)
      (rows (t.val+1)) (N (t.val+1)) := by
  rw [next_state t,h.change] at b ⊢
  have m := (h.paired v₁ t.isLt.le).1
  have a := h.track.legal t
  exact recover ⟨Subset.rfl,a.hub,a.on,a.support⟩ (m.scope_iff (w₁.step t)) h.sw.new b

theorem prices (a : Fin k) : (entries a).low.q = π a := (h.paired v₁ a.isLt.le).2

theorem thin : Short entries := by
  intro a i b
  rw [h.prices v₁]
  exact h.tight a i b

include φ f₀ e

theorem good (t : ℕ) (l : t ≤ k) : Valid Q ∅ (rows t) (N t) := by
  induction l using Nat.decreasingInduction with
  | self =>
    have d := φ.forest f₀.toSurface (h.top v₁ e)
    rw [run_val] at d
    exact initial (Harvest.Code.nilPivot φ.new _) d
  | of_succ i m ih => exact (h.towards v₁ (t:=⟨i,m⟩) ih).1

theorem history :
    ∃ u : Unroll.Path Q ∅ entries, (∀ t, u.x t = rows t) ∧ (∀ t ≤ k, u.L t = N t) := by
  have b : Bottom (rows 0) := by rw [start_states];exact (began_trim (n:=0) w₁ Q).2
  refine ⟨⟨rows,fun i => N (min i k),b,?_,?_⟩,fun _ => rfl,fun i d => by
    dsimp only; rw [min_eq_left d]⟩
  · intro i
    have v := h.good v₁ φ f₀ e (min i k) (min_le_right ..)
    simpa only [states,min_assoc,min_self] using v
  intro a
  simp only [min_eq_left a.isLt.le,min_eq_left (show a.val+1 ≤ k from a.isLt)]
  exact (h.towards v₁ (h.good v₁ φ f₀ e _ a.isLt)).2

end Schedule

end
end FastLDMI.Fold
