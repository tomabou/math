import FastLDMI.Blocking.Pipe.Tier.Serving

/-! TC1 and TD1 on all finite boards over arbitrary input fields. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w L t b a q C G p r : ℕ}
  {s : Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J P : Finset (Fin N)}


open Board Tips
namespace Epoch
namespace Mounted
variable {ll : Axis (Axes T I)} {tt : Axis T}
  {d : Curve.Sizes} {π : Plan} {θ : MM.Kernels} {X : Curve.Schedule}
  {A : Mat (Axes T (Axes T I)) K} {E₀ : MM.Seed} {Z₀ : Format.Kit}
  {ε : ℝ}

open Scaling

structure Uniform (p : Compressed.Catalog) (c ε : ℝ) : Prop where
  pos : 0 < c
  det : ∀ {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] (tt : Axis T) (ll : Axis (Axes T I)) n s H,
      Task.Deterministic (p.task (K:=K) tt ll n s H)
  run : ∀ {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] (tt : Axis T) (ll : Axis (Axes T I))
    {s : Slots (Axes T I)} {H : Finset (Axes T I)}
    {B : Matrix (Axes T I) (Axes T I) K} (live : Finset T) {goal n m w : ℕ},
    Compressed.Shape s H → Schedule.Useful n goal H.card →
    Alt (rearrange s B) → (∀ d, Reg (rearrange s B) (axes ∅ d) → d = ∅) →
    0 < goal → goal ≤ n → 1 + Fintype.card T + 2*Fintype.card (Axes T I) ≤ n →
    n ≤ m^2 → goal ≤ w^2 →
    ∃ t d g, Task.Under (p.task tt ll n s H) (rearrange s B,live,goal) (t,d)
      (budget (fee c ε n) n m w (Shelf.charged s.track s.hub H d).card) ∧
      Query.Selected (rearrange s B) live goal t d g

theorem uniform (h : 0 < ε) : ∃ p c, Uniform p c ε := by
  obtain ⟨r,v⟩ := Format.fine h
  obtain ⟨z,E,C,L,e,a⟩ := Schedule.obtain_supply v.1
  exact ⟨catalog z E,Schedule.constant z.depth C L ε,Schedule.positive ..,det z E,
    by
      intro T I K _ _ _ _ _ _ tt ll s H B live G n m w
      exact served h z E (e.symm ▸ v) a tt ll live⟩

end Mounted
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
