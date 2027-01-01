import FastLDMI.Window.Span.Trace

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


theorem activeCell (u₁ : a i ≠ .off) :
    ∃ j, z₁.on (inl j) ∧ x.m j = x.m i := by
  cases h : a i with
  | off => exact (u₁ h).elim
  | pin =>
    refine ⟨x.m i,(w.live _).mpr ?_,w.flow.fixed i⟩
    simp [velocity,w.flow.same (w.flow.fixed i),h,w.flow.fixed]
  | full =>
    have n : i ∉ t := by
      intro p;rw [(w.flow.special p).1] at h;contradiction
    obtain ⟨j,v,e,-⟩ := Bound.mem_solid.mp (w.full i h)
    cases j with
    | inr j => exact (w.blank j e).elim
    | inl j =>
      refine ⟨j,e,?_⟩
      by_cases p : j ∈ t
      · simp [display,problem,Motion.head,n,p] at v
      simpa [display,problem,Motion.head,n,p] using v

theorem parent (p : z₁.on (inl i)) (r₀ : i ∉ t) :
    ∃ j k, z₁.target (inl i) = inl j ∧ x.m j = x.m i ∧
      velocity x.m a j = 1 ∧ z₁.via (inl i) = some (inl k) ∧
      z₁.on (inl k) ∧ z₁.stamp (inl k) < z₁.stamp (inl i) ∧
      tight x.q x.B k j ≠ 0 := by
  obtain ⟨j,y,-,b,v₀⟩ := w.bare p r₀
  have r := w.order.links _ p
  have k₀ := w.order.earlier _ p _ p rfl
  rw [y] at r
  obtain ⟨g,d₀,-⟩ := r
  cases v : z₁.via (inl i) with
  | none => exact (d₀ (by simp [v,Trace.row,display,problem,Motion.source])).elim
  | some k =>
    rw [v] at g d₀ k₀
    cases k with
    | inr k => exact (w.blank k g).elim
    | inl k =>
      refine ⟨j,k,y,b,v₀,rfl,g,k₀,?_⟩
      change -tight x.q x.B k j ≠ 0 at d₀
      exact neg_ne_zero.mp d₀

theorem fullTarget (p : a i = .full) (n : x.m i ≠ i) :
    z₁.target (inl i) = inl (x.m i) := by
  have y : i ∉ t := by
    intro u;rw [(w.flow.special u).1] at p;contradiction
  have g := (w.live _).mpr (descends p n)
  rcases w.order.cell _ g with e|e
  · simp [display,problem,Motion.head,y,n] at e
  simpa [display,problem,Motion.head,y] using e.symm

end InForce

end SpanRun

end
end FastLDMI.Gliding
