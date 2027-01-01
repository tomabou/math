import FastLDMI.Stash.Height

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing
variable {X Y Z : List (Trace V)} {e : Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable [DecidableEq K] {G : Finset V}


open Meter
local notation "out" => (Grove.clean C P.mate x d 1)
local notation "low" => (Meter.top M C x)
local notation "high" => (Meter.top M C out)

theorem eligible (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q α f C d)
    (m : 3*a ≤ 4*C.card) (r : i ∈ C) (e : ¬ Huge M a C x d (rename x d i)) :
    Light C low high i := by
  by_cases g : d.mode (rename x d i) = .full
  · have y := size_max z w i
    by_cases b : M < (base C x d (rename x d i)).card
    · have t : ¬ a < 2*(base C x d (rename x d i)).card := fun f => e ⟨g,b,f⟩
      right
      change 3*size C out i ≤ 2*C.card
      omega
    left
    rw [top_height M _ r,rank_zero (by omega),top_height M _ r]
    exact rank_nonneg ..
  left
  rw [top_height M _ r,top_height M _ r]
  have u : rank C out i (M+1) ≤ rank C x i (M+1) + 0 := by
    apply rank_mono (Nat.succ_pos _) le_rfl
    intro t _
    rw [sub_zero]
    apply card_le_card
    intro j u
    obtain ⟨s,k⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨s,k.trans (no_growth z w g j)⟩
  simpa using u

theorem outside (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q α f C d)
    (b : C.card ≤ 2^n) (m : 3*a ≤ 4*C.card) (t : Avoid M a C x d G) :
    ↑(M^2 * (C\G).card) ≤ Meter.released M (M^2) n C x out 1 := by
  rw [Nat.cast_mul]
  apply Meter.credit_light b
    (((Meter.shift_clean z w).mono (subset_univ C)).top M (by decide))
    zero_lt_one sdiff_subset
  intro i r
  have g := mem_sdiff.mp r
  exact eligible z w m g.1 (t.2 i g.1 g.2)


end
end FastLDMI.Stash
