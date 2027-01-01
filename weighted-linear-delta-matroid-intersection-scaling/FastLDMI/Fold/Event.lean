import FastLDMI.Fold.Reach
import FastLDMI.Clip.Extend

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

def make (o : Event V K) (g : Action V K) (y : Stripe V K) (A : Matrix V V K) : Event V K :=
  ⟨o.scope,g.hub,g.row,o.len,(snapshot y A).toBed⟩

theorem back_m (h : a₀.hub ∈ o.scope) (l : ∀ i, Y.m i ∈ o.scope ↔ i ∈ o.scope) (i : V) :
    (install o a₀ Y X).m i = a₀.hub ↔ i ∈ o.scope := by
  simp only [install]
  split
  · simp_all
  next n => exact iff_of_false (fun u => n ((l i).mp (u.symm ▸ h))) n

theorem back_open (h : a₀.hub ∈ o.scope) (l : ∀ i, Y.m i ∈ o.scope ↔ i ∈ o.scope) :
    opening (install o a₀ Y X) a₀.hub (snapshot Y X).toBed Y.nodes = Y := by
  have r (i) (d : i ∉ o.scope) : i ≠ a₀.hub := by rintro rfl; contradiction
  have u : ∀ i, (opening (install o a₀ Y X) a₀.hub (snapshot Y X).toBed Y.nodes).nodes i =
      Y.nodes i := by
    intro i
    simp only [opening,back_m h l]
    by_cases d : i ∈ o.scope
    · exact if_pos d
    simp only [install,if_neg d,if_neg (r i d)]
  have q : ∀ i, (opening (install o a₀ Y X) a₀.hub (snapshot Y X).toBed Y.nodes).q i = Y.q i := by
    intro i; simp only [opening,back_m h l]; by_cases d : i ∈ o.scope <;> simp [snapshot,install,pay,d]
  have m : ∀ i, (opening (install o a₀ Y X) a₀.hub (snapshot Y X).toBed Y.nodes).m i = Y.m i := by
    intro i; simp only [opening,back_m h l]; by_cases d : i ∈ o.scope <;> simp [snapshot,install,d]
  change Stripe.mk _ _ _ = Stripe.mk Y.m Y.q Y.nodes
  exact (Stripe.mk.injEq ..).mpr ⟨funext m,funext q,funext u⟩

theorem back_emit (h : a₀.hub ∈ o.scope) (l : ∀ i, Y.m i ∈ o.scope ↔ i ∈ o.scope)
    (p : ∀ i, a₀.row i ≠ 0 → i ∈ o.scope) :
    emit (install o a₀ Y X) a₀.hub o.len a₀.row (snapshot Y X).toBed = make o a₀ Y X := by
  have w : covers (install o a₀ Y X) a₀.hub = o.scope := by ext; simp [covers,back_m h l]
  have e : (fun i => if (install o a₀ Y X).m i = a₀.hub then a₀.row i else 0) = a₀.row := by
    ext i; rw [if_congr (back_m h l i) rfl rfl]; split
    · rfl
    next n => exact (by_contra fun d => n (p i d)).symm
  rw [emit,w,e]; rfl

end
end FastLDMI.Fold
