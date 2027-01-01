import FastLDMI.Reframe.Strict

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Reframe
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}
variable {N₀ : ℕ → Matrix V V K} {π : ℕ → V → ℤ} {g : Fin k → Action V K}
  {X : Store V K}
open Fold
local notation "ticket" => (Fold.labels s g π)
local notation "entries" => (Fold.expose v (Response.began w Q) s g (sheet s g π N₀ Q))
open Pulse

variable {C : Finset V} {r : Path P U s} {M R H : ℕ} {α γ : Fin k}
open Stability

def mass (s : Fin k → Event V K) (J : Finset (Fin k)) :=
  ∑ a ∈ J, (s a).len.toNat

theorem mass_le (r : Path P U s) (e : r.x k = stripe X)
    (d : ∀ a ∈ J, i ∈ (s a).scope ∧ j ∈ (s a).scope) :
    (mass s J : ℤ) ≤ joint X i j := by
  have go (t : ℕ) (a : t ≤ k) :
      (mass s (J.filter fun x => x.val < t) : ℤ) ≤ Fold.depthAt (r.x t) i j := by
    induction t with
    | zero => simp [Fold.zero r.bottom,mass]
    | succ t ih =>
      let b : Fin k := ⟨t,a⟩
      have h := ih (Nat.le_of_succ_le a)
      rw [Fold.add (r.step b)]
      by_cases p : b ∈ J
      · have w : (J.filter fun x => x.val < t+1) = insert b (J.filter fun x => x.val < t) := by
          ext y
          simp only [mem_filter,mem_insert]
          by_cases u : y = b
          · subst y;simp [p,b]
          have : y.val ≠ t := fun e => u (Fin.ext e)
          grind
        have x : b ∉ J.filter (fun x => x.val < t) := by simp [b]
        rw [if_pos (d b p),w,mass,sum_insert x,Nat.cast_add]
        apply add_le_add _ h
        omega
      have w : (J.filter fun x => x.val < t+1) = (J.filter fun x => x.val < t) := by
        ext y
        have g : y ∈ J → y.val ≠ t := fun c e => p ((show y = b from Fin.ext e) ▸ c)
        simp only [mem_filter];grind
      rw [w]
      exact le_add_of_nonneg_of_le (by split <;> omega) h
  have q := go k le_rfl
  rw [e] at q
  simpa only [Fin.isLt,filter_true_of_mem (fun _ _ => trivial)] using q

theorem large_bound (r : Path P U s) (e : r.x k = stripe X) (i : V) (M : ℕ) :
    (mass s (large s i M) : ℤ) ≤ Meter.above M univ X i := by
  by_cases b : 0 < (mass s (large s i M) : ℤ)
  · have t : (large s i M).Nonempty := by
      by_contra c
      rw [not_nonempty_iff_eq_empty.mp c] at b
      simp [mass] at b
    let a := (large s i M).min' t
    obtain ⟨p,q⟩ := (mem_filter.mp (min'_mem _ t)).2
    apply Meter.rank_at (Nat.succ_pos M) b
    apply le_trans q
    apply card_le_card
    intro j y
    refine mem_filter.mpr ⟨mem_univ _,mass_le r e (fun c z => ?_)⟩
    have w := (mem_filter.mp z).2.1
    exact ⟨w,r.laminar (min'_le _ _ z) p w y⟩
  exact (le_of_not_gt b).trans (Meter.rank_nonneg ..)

end
end FastLDMI.Reframe
