import FastLDMI.Tier.Rewrite.Splice

/-! # Reading the updated prices and coordinates on a component -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse Replay MM MM.Schur
variable {m k j₀ : ℕ} {e : V ≃ Fin m} {r : Axis V}
  {F : Stream.Jobs V K k} {α : Fin k} {T : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Rect K k m} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {d : j₀ ≤ k}


def area (z : Route.Locus policy F) (α : Fin k) :=
  (z.stage (α.val+1)).part (F α).item.hub

theorem area_scope (z : Route.Locus policy F) (α : Fin k) : Scope (F α) (area z α) :=
  fun i => ((z.step α).scope i).symm

theorem encoded (z : Route.Locus policy F) (e : V ≃ Fin m) (i : V) (j : ℕ) :
    z.group e j (e i) = (z.stage j).m i := by
  change (z.stage j).m (e.symm (e i)) = _
  simp

theorem inside_area (z : Route.Locus policy F) (e : V ≃ Fin m) (α : Fin k) (i : V) :
    inside e F α (e i) ↔ area z α i := by
  simp [inside,Trial.region,area_scope z α i]

theorem via (e : V ≃ Fin m) (t : ℕ) (d : t ≤ k)
    (C : V → Prop) (w : Sectional.Closed (z.stage t).m C) :
    Sectional.Closed (z.group e t) (C ∘ e.symm) :=
  fun _ _ y => w y

theorem next_closed (z : Route.Locus policy F) (α : Fin k) :
    Sectional.Closed (z.stage α).m (area z α) :=
  fun _ _ u => by unfold area Traverse.State.part; rw [(z.step α).finer u]

theorem scope_closed (z : Route.Locus policy F) (α : Fin k) :
    Sectional.Closed (z.stage (α.val+1)).m (area z α) :=
  fun _ _ u => by unfold area Traverse.State.part; rw [u]

namespace Live
variable (h : Replay.Run z r e B X T v R)
include h

theorem grouped (d : j₀ ≤ k) :
    Grouped (z.stage j₀).m (transport z e T v j₀ d) := by
  intro i j n
  have y := h.stage_grouped d (i:=both e i) (j:=both e j) n
  simpa only [Function.comp_apply,spot,encoded] using y

theorem inside (α : Fin k) : area z α (center e v α) := by
  apply (inside_area z e α _).mp
  rw [center,Equiv.apply_symm_apply]
  exact h.correct.center z.ordered h.answers α

theorem grow (α : Fin k) (u : area z α i) :
    value z e T v (α.val+1) i =
      Polar.grow (value z e T v α) (center e v α) (F α).item.len i := by
  rw [value,Function.comp_apply,h.inside_price α ((inside_area ..).mpr u)]
  simp only [Polar.grow,center,value,Function.comp_apply,Equiv.eq_symm_apply]

theorem away (α : Fin k) (u : ¬area z α i) :
    value z e T v (α.val+1) i = value z e T v α i :=
  h.outside_price α (mt (inside_area ..).mp u)

theorem parity (d : j₀ ≤ k) (i : V) :
    value z e T v j₀ i % 2 = (z.stage j₀).q i % 2 := by
  induction j₀ with
  | zero =>
    change flipPrice (z.prices e 0) T (e i) % 2 = _
    have v₀ : z.prices e 0 (e i) = (z.stage 0).q i := by
      change (z.stage 0).q (e.symm (e i)) = _
      simp
    rw [flipPrice,v₀]
    split <;> omega
  | succ j ih =>
    let α : Fin k := ⟨j,d⟩
    have v₀ := ih (Nat.le_of_succ_le d)
    by_cases t : area z α i
    · have u := congrFun (z.upper_price e α) (e i)
      have y : Trial.region e (F α) (e i) := (inside_area z e α i).mpr t
      rw [raised,extend_eq y,(z.step α).flipped] at u
      change (z.stage (j+1)).q (e.symm (e i)) = _ at u
      simp only [Equiv.symm_apply_apply,Polar.grow,flipPrice,Function.comp_apply] at u
      rw [grow h α t,Polar.grow]
      dsimp only [α] at *
      split_ifs at * <;> omega
    rw [away h α t,← ((z.step α).outside (mt (area_scope ..).mpr t)).2.1]
    exact v₀

theorem rates_eq (g : Marked z e T v α u) :
    rates e F v α u = value z e T v (α.val+1) := by
  ext i
  rw [rates,g.price]
  by_cases c : area z α i
  · rw [if_pos ((area_scope ..).mp c),grow h _ c]
  rw [if_neg (mt (area_scope ..).mpr c),away h _ c]


end Live

end
end FastLDMI.Tier.Rewrite
