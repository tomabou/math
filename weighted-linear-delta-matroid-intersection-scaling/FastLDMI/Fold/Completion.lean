import FastLDMI.Fold.Same
import FastLDMI.Wipe.Costs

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
local notation "headY" => (Pulse.val (Replay.Code.run v₁ s a₁ seed book))
local notation "tapeY" => List.ofFn (labels s a₁ π)
include h

theorem wipe : (List.ofFn entries).map Wipe.erase = tapeY := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext a
  change Event.mk _ _ _ _ (Bed.mk id (entries a).low.q 0) = _
  rw [h.prices v₁];rfl

include φ f₀ e
theorem result :
    ∃ u : Unroll.Path Q ∅ entries, u.x k = stripe headY ∧ u.L k = N k ∧
      Harvest.Closed u (headY).B := by
  obtain ⟨u,a,b⟩ := h.history v₁ φ f₀ e
  have d : u.x k = stripe headY := by rw [run_val,a];rfl
  refine ⟨u,d,b k le_rfl,Harvest.closed φ.new ?_ d⟩
  rw [b _ le_rfl]
  exact φ.forest f₀.toSurface (h.top v₁ e)

theorem geometry (i j : V) :
    Stability.joint headY i j = Stability.joint J₀ i j := by
  obtain ⟨u,d,_⟩ := h.result v₁ φ f₀ e
  exact same_joint w₁ u e d (fun _ => rfl) (fun _ => rfl) _ _

variable [DecidableEq K]
theorem contacts (F : Setup T K v₁ v₁ M β R) (b : Bounded s (R*M)) (z : k ≤ v₁.len) :
    (Thaw.restore T v₁ tapeY (form N (-Q.mat) k)).Ensures
      (fun A => A = book) (Thaw.cost M β R) := by
  obtain ⟨u,d,_⟩ := h.result v₁ φ f₀ e
  have w := Thaw.restore_ok F u b z (form N (-Q.mat) k)
  change (Thaw.restore _ _ tapeY _).Ensures (fun A => A = layer (labels s a₁ π) _ 0) _
  rw [Fold.start,← h.wipe v₁,Wipe.restore,← List.map_reverse,Wipe.lower]
  exact w

theorem apply_new (F : Setup T K v₁ v₁ M β R) (b : Bounded s (R*M)) (z : k ≤ v₁.len)
    (j₀ : ∃ c, Crossing.Width entries D c ∧ (∑ a,c a) ≤ p) (A : Matrix V V K) :
    let H := Shear.transport true (omitFlag D 0 v₁.len) tapeY
    (Peel.both T v₁ M (M^2) true D 0 v₁.len tapeY A).Ensures (fun B => B = Hᵀ * A * H)
      (Wipe.fee M v₁.len β R p) := by
  obtain ⟨u,d,_⟩ := h.result v₁ φ f₀ e
  rw [← h.wipe v₁]
  exact Wipe.run 0 v₁.len true A F u b (h.thin v₁) j₀ z

end Schedule

end
end FastLDMI.Fold
