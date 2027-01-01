import FastLDMI.Fold.Event
import FastLDMI.Unroll.Count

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

theorem recover (h : Legal o.scope (make o a₀ Y X))
    (l : ∀ i, Y.m i ∈ o.scope ↔ i ∈ o.scope) (r : Alt Q.mat)
    (v : Valid Q U (install o a₀ Y X) (fan a₀.hub a₀.row * A₀)) :
    Valid Q U Y A₀ ∧ Step Q U Y A₀ (make o a₀ Y X)
      (install o a₀ Y X) (fan a₀.hub a₀.row * A₀) := by
  have u : a₀.hub ∈ o.scope := h.hub
  have z : (install o a₀ Y X).m a₀.hub = a₀.hub := if_pos u
  have b : (install o a₀ Y X).nodes a₀.hub =
      Twig.fork o.len a₀.row (snapshot Y X).toBed Y.nodes := if_pos rfl
  obtain ⟨G,d⟩ := v.opens z b
  have e := back_emit (X:=X) u l h.support
  have w := d.matrix
  rw [e] at w
  have m := congrArg (fun H => (fan a₀.hub a₀.row)⁻¹ * H) w
  change (fan a₀.hub a₀.row)⁻¹ * (fan a₀.hub a₀.row * A₀) =
    (fan a₀.hub a₀.row)⁻¹ * (fan a₀.hub a₀.row * _) at m
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ (fan_unit (show
    a₀.row a₀.hub = 1 from h.on)),Matrix.one_mul,Matrix.one_mul] at m
  have t := Step.branch d
  have p := d.fresh r
  rw [back_open u l,← m,e] at t
  rw [back_open u l,← m] at p
  exact ⟨p,t⟩

end
end FastLDMI.Fold
