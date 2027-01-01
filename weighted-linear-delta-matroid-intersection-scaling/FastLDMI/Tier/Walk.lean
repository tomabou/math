import FastLDMI.Tier.Signal
import FastLDMI.Pulse.Core

/-!
# Transport of numerical gaps through a physical step

A selected terminal loses the full step length. The scope condition
ensures the other live terminals keep their prices, so the collection
of active rows can be chosen afresh before each call.
-/


open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor Scaling
noncomputable section

variable {T I G K V : Type} [Fintype T] [Fintype I] [Fintype G]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [Field K]
    {A : Mat (Axes T I) K} {F : Polar.Layout T I G K}
    {t U : Finset T} {o d : Finset I} {p : T → ℤ} {w b : I → ℤ}
    {r : Record I} {S : Chart T I K}
    {P : Book (Axes T I) K} {x : Bed (Axes T I) K} {M : Polar.Change (Axes T I) K}


open Numeric Motion
variable {y : Numeric.Face T I K} {B : Numeric.Tree T V}
  {J : Finset (Axes T I)} {g : ℤ}
  {x' : Bed (Axes T I) K} {M' : Polar.Change (Axes T I) K}
  {i j : T} {R : Type} {f : Axes T I → R} {s : R → R → ℤ}
  {u : V → ℤ}
variable {D : Finset V} {δ θ : ℤ} {Y : Bin (Axes T I) K} {w' : Store (Axes T I) K}
  {S' : Type} {f' : Axes T I → S'} {s' : S' → S' → ℤ} {a' : Axes T I → ℤ}
  {d' : Motion.Decision (Axes T I) K} {c : ℤ}

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] in
theorem Localized.trim (m : Localized B U x f s) (p : t ⊆ U) : Localized B t x f s :=
  ⟨m.placed,m.pos,fun _ i _ j => m.separate _ (p i) _ (p j)⟩

omit [Fintype T] [Fintype I] in
theorem Localized.single (m : Localized B U x f s) (p : i ∈ U)
    (sel : ∀ i, i ∈ t ↔ i ∈ U ∧ B.pos i ∈ D) (n : i ∉ t) :
    ∀ j ∈ terms I t, f j ≠ f (inl i) := by
  intro j e h
  obtain ⟨j,w,rfl⟩ := mem_image.mp e
  have a := (sel j).mp w
  have r := m.separate _ a.1 _ p h
  exact n ((sel i).mpr ⟨p,r ▸ a.2⟩)


namespace Signal
variable (z : Signal A b B y r P x M w'.toBed M' t u)
include z

theorem proceed (h : Move P Y w' M' d' δ θ) (v : Plan w'.m w'.B (terms I t) w'.q c d') :
    Signal A b B y r P x M (advance P.mate w' d' δ).toBed
      (Tier.moved P.mate w' M' d' δ) t (fun i => u i + δ) := by
  refine ⟨z.before,z.valid,z.proj,⟨h.advance.1.toSheet,h.orient z.current.orient⟩,z.live,?_⟩
  intro i a
  rw [z.delta _ a,moving_price (P := P.toInput) v _ ((in_terms i).mpr a)]
  ring

theorem finish {p : T → ℤ} (v : ∀ i ∈ y.chart.live, w'.q (inl i) = -(2*p i)) :
    Seat A r y.chart.live p (weight b y.marks) P w'.toBed M' :=
  ⟨z.current.sheet,z.before.input,z.before.seen,z.before.correct,v,z.current.orient⟩

variable [DecidableEq K]

theorem gap (axis : Axis (Axes T I)) (w : Cache P Y All w' M')
    (k : ∀ i ∈ t, -u (B.pos i) % 2 = c % 2)
    (loc : Localized B y.chart.live w'.toBed f s)
    (sel : ∀ i, i ∈ t ↔ i ∈ y.chart.live ∧ B.pos i ∈ D) :
    (Arbor.Code.step axis (P.mate,w',terms I t)).1 = ∅ ↔
      ∀ v ∈ D, ¬B.AtGap y.chart v (u v) := by
  rw [← z.stopped (loc.trim z.live) sel]
  have b₀ := (w.active (z.active rfl k)).base
  refine ⟨Arbor.Code.stops axis b₀,fun n => eq_empty_iff_forall_notMem.mpr fun i a =>
    n _ ((Motion.Code.mem_choices axis (x := Arbor.Code.snapshot w' (terms I t)) b₀ i).mp a)⟩

theorem step (axis : Axis (Axes T I)) (w : Cache P Y All w' M') (m : Clear Y All w' θ)
    (k : ∀ i ∈ t, -u (B.pos i) % 2 = c % 2)
    (loc : Localized B y.chart.live w'.toBed f s)
    (sel : ∀ i, i ∈ t ↔ i ∈ y.chart.live ∧ B.pos i ∈ D)
    (ret : Retreat f s f' s' a' 1 (terms I t)) (g : 1 ≤ θ)
    (v : ∀ r ∈ D, ¬B.AtGap y.chart r (u r)) :
    let y' := (Pulse.eval (Arbor.Code.execute axis K) (P.mate,w',terms I t))
    y'.time ≤ 1+192000*(axis.len+1)^2 ∧ y'.val.1 = ∅ ∧
    ∃ M₂, Cache P Y All y'.val.2 M₂ ∧ Clear Y All y'.val.2 (θ-1) ∧
      Placed f' s' y'.val.2.toBed ∧
      Signal A b B y r P x M y'.val.2.toBed M₂ t (fun i => u i + 1) ∧
      ∀ i ∈ y.chart.live, i ∉ t → y'.val.2.q (inl i) = w'.q (inl i) := by
  have y₀ := z.active rfl k
  have p := (z.stopped (loc.trim z.live) sel).mpr v
  have sc := w.select y₀ loc.pos loc.placed p axis
  have plan := w.plan y₀ axis p
  have act := w.motion y₀ axis p m g (w.unit_stride plan)
  refine ⟨Pulse.eval_le _ _,(z.gap axis w k loc sel).mpr v,_,
    act.advance.1,act.advance.2,act.placed sc ret loc.placed,z.proceed act plan,?_⟩
  intro i j n
  exact Scope.frozen (P := P.toInput) sc (loc.single j sel n)

end Signal

end
end FastLDMI.Tier
