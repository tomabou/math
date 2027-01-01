import FastLDMI.Tier.Route.Budget
import FastLDMI.Tier.Sectional.Local

/-! # Filtered physical part of a materialized grid -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}


theorem core_act (Z : Grid (Fin m) (Fin n) K) (L : Sq K m) :
    core ((act (Fin n) L)ᵀ * Z * act (Fin n) L) = Lᵀ * core Z * L := by
  ext i j
  simp [Frontier.core, Matrix.mul_apply,Fintype.sum_sum_type,act]

theorem core_add (Z : Grid (Fin m) (Fin n) K) (Y : Sq K m) :
    core (Z + Frontier.pad (Fin n) Y) = core Z + Y := rfl

theorem core_gate (Z : Grid (Fin m) (Fin n) K) (i : Fin m) (w : Fin n) :
    core (Z + tie K i w) = core Z := by
  ext
  simp [Frontier.core,tie_core]

theorem core_valid {P : Packet (Fin m) K} {p : Fin m → ℤ}
    (g : P.Valid p) (w u : Fin n)
    (b : Trial.Confined C P.linear) (a : Alt Z)
    (h : Sectional.Allowed C (P.target p) (core Z)) :
    Alt (P.opened Z w u) ∧ Sectional.Allowed C p (core (P.opened Z w u)) := by
  have q := relocate_alt a P.hub w
  have y := congr_alt (alt_sum q (pad_alt _ (alt_neg g.alt))) (act (Fin n) P.linear)
  refine ⟨relocate_alt y P.initial u,?_⟩
  rw [Packet.opened,core_relocate y]
  apply Sectional.Allowed.cleaned _ (core_alt y)
  rw [core_act,core_add,core_relocate a]
  exact ((h.cleaned (core_alt a)).add g.strict.filter.neg).conjugate b g.basis.filt

namespace Step
variable (z : Step policy x s y)
include z

theorem head_valid (w u : Fin n) (a : Alt Z)
    (h : Sectional.Allowed (Trial.region e s) (lower e s) (core Z)) :
    Alt (Trial.head e s w u Z) ∧
      Sectional.Allowed (Trial.region e s) (x.q ∘ e.symm) (core (Trial.head e s w u Z)) := by
  unfold Trial.head
  cases t : s.frame with
  | none =>
    refine ⟨alt_sum a (spoke_alt ..),?_⟩
    rw [core_gate,← z.unchanged e t]
    exact h
  | some v =>
    obtain ⟨b,f⟩ := core_valid (packet_valid e z.good v t) w u
      ((Trial.localize e z.good).mixing v) a
      (h.congr (fun _ y => (z.target e t y).symm))
    exact ⟨b,f.congr (fun _ => z.source e t)⟩

theorem action_valid (w u : Fin n) (a : Alt Z)
    (h : Sectional.Allowed (Trial.region e s) (lower e s) (core Z)) :
    Alt (Trial.action e s w u Z) ∧
      Sectional.Allowed (Trial.region e s) (x.q ∘ e.symm) (core (Trial.action e s w u Z)) := by
  obtain ⟨b,f⟩ := z.head_valid w u a h
  unfold Trial.action
  refine ⟨alt_sum (congr_alt b _) (pad_alt _ (alt_neg (contact_alt z.good e))),?_⟩
  rw [core_add,core_act]
  exact (f.conjugate (Trial.localize e z.good).linear (z.ready e).compatible.filt).add
    (z.contact_filter e).neg

end Step

end
end FastLDMI.Tier.Route
