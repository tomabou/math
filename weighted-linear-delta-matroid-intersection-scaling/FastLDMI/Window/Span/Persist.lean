import FastLDMI.Window.Span.Keep

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace SpanRun
open Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}
namespace InForce
variable (w : InForce x a t c z₁)
include w


theorem proceed (m₁ : y.m = x.m) (s₀ : Stable x y a) :
    z₁.Ordered (display y t) := by
  have h : (display y t).hub = (display x t).hub := by simp [display,problem,m₁]
  refine ⟨w.order.real,w.order.unique,?_,w.order.passive,?_,?_,?_⟩
  · rw [h];exact w.order.assigned
  · rw [h];exact w.order.cell
  · rw [h];exact w.order.earlier
  intro i p
  obtain ⟨v₀,c₀,r₀⟩ := w.order.links _ p
  have k := w.row p (w.order.passive _ p) (w.order.assigned _ p) s₀
  refine ⟨v₀,by rw [k _ v₀];exact c₀,?_⟩
  intro d₀ u₀ n
  rw [k _ u₀] at n
  exact r₀ _ u₀ n

theorem later (p : Route P Y t c θ x a f l y M) (s₀ : Stable x y a) :
    InForce y a t (c-l) z₁ := by
  have h := p.beginAt.cache.active p.beginAt.active
  refine ⟨?_,⟨h.base.fix,h.alt,h.base.alone⟩,?_,w.blank,?_,w.proceed p.names s₀⟩
  · rw [p.names,p.pricesEq];exact w.flow.after _
  · rw [p.names];exact w.live
  intro i t₀
  obtain ⟨j,v,e,n⟩ := Bound.mem_solid.mp (w.full _ t₀)
  apply Bound.mem_solid.mpr
  have z : (display y t).hub = (display x t).hub := by simp [display,problem,p.names]
  exact ⟨j,by rw [z];exact v,e,by rw [z];exact n⟩

theorem distant (e : Calm x a) :
    ∀ i k j, z₁.on i → (display x t).hub j = (display x t).hub i →
      ¬z₁.on k → ¬z₁.on j → (display x t).B k j = 0 := by
  rintro (i|i) (k|k) (j|j) p h n v
  · apply e _ _ _ (w.belongs p v h)
    have := (w.live _).not.mp n
    have := velocity_cases x.m a k
    omega
  all_goals simp [display,problem,Motion.extend] <;> exact (w.blank i p).elim

end InForce

end SpanRun

end
end FastLDMI.Gliding
