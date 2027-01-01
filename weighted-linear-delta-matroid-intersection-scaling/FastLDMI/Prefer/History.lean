import FastLDMI.Tier.Forced.Loop

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Polar.Frontier MM MM.Schur TimeSplit Sweep Pulse Tier.Forced
open Tier.Emit (ordinal ordinal_len)
noncomputable section
variable {K : Type} [Field K] {n k t p H : ℕ} {a i : Fin k} {j h : Fin n}
  {Z : Zones k n} {R : Rect K k n} {u : Fin k → Fin n} {ℓ : Fin k → ℤ}
  {q : Fin n → ℤ} {x : Fin n → K} {w : Adapt.Output K k n} {b : Adapt.Stage K n}

structure History (u : Fin k → Fin n) (R : Rect K k n) (Z : Zones k n)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) (w : Adapt.Output K k n) (t : ℕ) : Prop where
  done : Adapt.Done true R Z ℓ q w t
  prefer : ∀ i : Fin k, i.val < t →
    Pivots (Adapt.prices w.step q i.val) (Adapt.travel w.step (R i) i.val) (u i) →
    (w.step i).hub = u i

theorem History.advance {q₁ : Fin n → ℤ} (r : History u R Z ℓ q w a.val)
    (p : Adapt.AtRow true (Adapt.travel w.step (R a) a.val) w.final (Z a) (ℓ a) b)
    (d : q₁ = b.pay w.final)
    (y : Pivots w.final (Adapt.travel w.step (R a) a.val) (u a) → b.hub = u a) :
    History u R Z ℓ q (Adapt.advance w a b q₁) (a.val+1) := by
  let c := Function.update w.step a b
  have v (j : ℕ) (z : j ≤ a.val) (i : Fin k) (t : i.val < j) : c i = w.step i :=
    Function.update_of_ne (by omega) ..
  refine ⟨r.done.advance p d,?_⟩
  intro i z
  change Pivots (Adapt.trace Adapt.Stage.pay c q i.val) (Adapt.trace Adapt.Stage.act c (R i) i.val)
    (u i) → (c i).hub = u i
  rw [Adapt.trace_agree (v i.val (by omega)),Adapt.trace_agree (v i.val (by omega))]
  by_cases e : i = a
  · subst i
    rw [show c a = b from Function.update_self ..]
    rwa [r.done.last] at y
  rw [v a.val le_rfl i (by omega)]
  exact r.prefer _ (by omega)

variable [DecidableEq K]

def choose (pos : 0 < n) (u : Fin k → Fin n) (i : Fin k) (q : Fin n → ℤ) (x : Fin n → K) :=
  do let h ← read u i
     let s ← Pulse.cons h (List.finRange n)
     invoke (Adapt.pick pos q x s)

theorem choose_spec (pos : 0 < n) (u : Fin k → Fin n) (i : Fin k) (q : Fin n → ℤ) (g : x ≠ 0) :
    let h := choose pos u i q x
    Pivots q x h.val ∧ (Pivots q x (u i) → h.val = u i) ∧ h.time ≤ 40 + n*19 := by
  simp only [choose,bind_time,bind_val,Pulse.read,Pulse.cons,invoke_time,invoke_val,Adapt.pick_cost,
    List.length_cons,List.length_finRange]
  have a := Adapt.pick_best pos q x (u i :: List.finRange n)
  have b := Adapt.pick_pivots pos q g
  refine ⟨⟨(a _ (by simp) b.1).1,fun i e => (a _ (by simp) e).2⟩,?_,by omega⟩
  intro p
  rw [Adapt.pick]
  exact if_pos (by simp [Adapt.preferred,p.1,p.2 _ b.1])

end
end FastLDMI.Prefer
