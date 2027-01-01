import FastLDMI.Reframe.Replay
import FastLDMI.Meter.High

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

theorem separated {x y : Stripe V K} (e : Step P U x A o y B) :
    ∃ i ∈ o.scope, x.m i ≠ x.m o.hub := by
  cases e with
  | @branch _ _ h l f b _ a v =>
    obtain ⟨i,p,d⟩ := v.branch.split
    exact ⟨i,by simp [emit,covers,p],by simpa only [opening,emit,if_pos v.fixed,if_pos p] using d⟩

theorem grows (r : Path P U s) (b : α < γ) (p : i ∈ (s α).scope) (q : i ∈ (s γ).scope) :
    (s α).scope.card < (s γ).scope.card := by
  apply card_lt_card
  refine ⟨r.laminar b.le p q,?_⟩
  intro h
  obtain ⟨j,e,d⟩ := separated (r.step γ)
  exact d (r.later (r.together (h e) (h (r.step γ).hub)) b γ.isLt.le)

def small (s : Fin k → Event V K) (i : V) (M : ℕ) :=
  univ.filter fun a => i ∈ (s a).scope ∧ (s a).scope.card ≤ M

def large (s : Fin k → Event V K) (i : V) (M : ℕ) :=
  univ.filter fun a => i ∈ (s a).scope ∧ M < (s a).scope.card

theorem small_bound (r : Path P U s) (i : V) (M : ℕ) : (small s i M).card ≤ M := by
  let f := fun a => (s a).scope.card
  have e : Set.InjOn f (small s i M) := by
    intro a x b y h
    change a ∈ small s i M at x
    change b ∈ small s i M at y
    have p := (mem_filter.mp x).2.1
    have q := (mem_filter.mp y).2.1
    rcases lt_trichotomy a b with t|t|t
    · exact ((grows r t p q).ne h).elim
    · exact t
    exact ((grows r t q p).ne h.symm).elim
  have w : (small s i M).image f ⊆ Ioc 0 M := by
    intro j t
    obtain ⟨a,c,rfl⟩ := mem_image.mp t
    exact mem_Ioc.mpr ⟨card_pos.mpr ⟨i,(mem_filter.mp c).2.1⟩,(mem_filter.mp c).2.2⟩
  simpa [card_image_of_injOn e] using card_le_card w

end
end FastLDMI.Reframe
