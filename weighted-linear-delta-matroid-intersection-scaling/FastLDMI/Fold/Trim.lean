import FastLDMI.Fold.Steps
import FastLDMI.Ridge.Normal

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

theorem grow_trim (h : a₀.hub ∈ o.scope) (l : ∀ i, Y.m i ∈ o.scope ↔ i ∈ o.scope)
    (p : ∀ i, a₀.row i ≠ 0 → Y.q i ≤ Y.q a₀.hub + 2*o.len)
    (d : Trimmed n Y) (X : Matrix V V K) : Trimmed n (install o a₀ Y X) := by
  intro i
  by_cases b : i ∈ o.scope
  · have w : group (install o a₀ Y X) i = fun j => j ∈ o.scope := by
      ext j; rw [group,(back_m h l i).mpr b,back_m h l]
    rw [w,(back_m h l i).mpr b,show (install o a₀ Y X).nodes a₀.hub = _ from
      if_pos (rfl : a₀.hub = a₀.hub)]
    refine .fork (fun v => by have := v _ b; cases this) (fun _ i _ => p i) ?_
    intro j v
    have t : region (fun j => j ∈ o.scope) Y.m (Y.m j) = group Y j := by
      ext u
      exact ⟨fun k => k.2,fun e =>
        ⟨(l u).mp ((show Y.m u = Y.m j from e).symm ▸ (l j).mpr v),e⟩⟩
    change Tier.Clipped n .empty (region _ Y.m (Y.m j)) (Y.m j) (Y.nodes (Y.m j))
    rw [t];exact d j
  have g : Y.m i ≠ a₀.hub := fun u => b ((l i).mp (u.symm ▸ h))
  have w : group (install o a₀ Y X) i = group Y i := by
    ext j
    by_cases z : j ∈ o.scope
    · rw [group,group,(back_m h l j).mpr z,show (install o a₀ Y X).m i = Y.m i from if_neg b]
      exact iff_of_false (Ne.symm g) (fun e => b ((l i).mp (e ▸ (l j).mpr z)))
    simp only [group,install,if_neg z,if_neg b]
  rw [w,show (install o a₀ Y X).m i = Y.m i from if_neg b,
    show (install o a₀ Y X).nodes (Y.m i) = Y.nodes (Y.m i) from if_neg g]
  exact d i

theorem began_trim (w : Unroll.Path P D s) (Q : Input V K) :
    Trimmed n (Response.began w Q) ∧ Bottom (Response.began w Q) := by
  constructor
  · intro i
    dsimp only [Response.began,Ground.bottom,Ground.low]
    split
    · exact .point
    exact .pair
  intro i l f b a
  dsimp only [Response.began,Ground.bottom,Ground.low]
  split <;> simp

namespace Schedule
variable (h : Schedule w₁ Q a₁ π N)
include h
theorem normal (v : Axis V) :
    Tier.Normal n .empty All
      (Replay.Code.run v s a₁ (Response.began w₁ Q) (sheet s a₁ π N Q)).val := by
  have go (t : ℕ) (b : t ≤ k) :
      Trimmed n (states v (Response.began w₁ Q) s a₁ (sheet s a₁ π N Q) t) := by
    induction t with
    | zero => rw [start_states];exact (began_trim _ _).1
    | succ t ih =>
      let a : Fin k := ⟨t,b⟩
      obtain ⟨m,u⟩ := h.paired v (show t ≤ k by omega)
      rw [next_state a]
      apply grow_trim (h.action a).hub (m.scope_iff (w₁.step a)) _ (ih (by omega))
      rw [u]
      exact h.tight a
  rw [run_val]
  intro i _
  have x := go _ le_rfl i
  rw [group_full] at x
  exact x
end Schedule

end
end FastLDMI.Fold
