import FastLDMI.Reframe.Mass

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

theorem count_large (r : Path P U s) (i : V) (M : ℕ) :
    (large s i M).card ≤ mass s (large s i M) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
    (sum_le_sum (s:=large s i M) (f:=fun _ => (1 : ℕ)) (g:=fun a => (s a).len.toNat)
      (fun a _ => (r.step a).length))

theorem depth (r : Path P U s) (e : r.x k = stripe X)
    (c : Meter.Cap M univ X H) : Bounded s (H + M) := by
  intro i
  have w := (large_bound r e i M).trans (c _ (mem_univ _))
  have g := (count_large r i M).trans (Int.ofNat_le.mp w)
  have d : (univ.filter fun a => i ∈ (s a).scope) ⊆ large s i M ∪ small s i M := by
    intro a h
    obtain ⟨x,y⟩ := mem_filter.mp h
    rw [mem_union]
    rcases lt_or_ge M (s a).scope.card with p|p
    · exact Or.inl (mem_filter.mpr ⟨x,y,p⟩)
    exact Or.inr (mem_filter.mpr ⟨x,y,p⟩)
  exact (card_le_card d).trans ((card_union_le ..).trans (Nat.add_le_add g (small_bound r i M)))

theorem fit (r : Path P U s) (e : r.x k = stripe X)
    (c : Meter.Cap M univ X ((R-1)*M)) (h : 1 ≤ R) : Bounded s (R*M) := by
  have g := depth r e c
  rwa [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel h] at g

end
end FastLDMI.Reframe
