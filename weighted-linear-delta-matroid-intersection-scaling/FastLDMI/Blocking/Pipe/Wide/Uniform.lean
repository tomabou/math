import FastLDMI.Blocking.Pipe.Wide.Serving

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w L t b a q C G p r : ℕ}
  {s : Global.Finder.Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J P : Finset (Fin N)}


open Board Tips
namespace Mounted
variable {ll : Axis (Axes T I)} {tt : Axis T}
  {d : Curve.Sizes} {ω : BandInput.Swift.Reader} {θ : MM.Kernels} {X : Tools}
  {A : Mat (Axes T (Axes T I)) K} {E₀ : MM.Seed} {Z₀ : Format.Kit}
  {ε : ℝ}
variable {edge : Slots}


open Scaling

structure Uniform (p : Compressed.Catalog) (c ε : ℝ) : Prop where
  pos : 0 < c
  det : ∀ {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] (tt : Axis T) (ll : Axis (Axes T I)) n s H,
      Task.Deterministic (p.task (K:=K) tt ll n s H)
  run : ∀ {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] (tt : Axis T) (ll : Axis (Axes T I))
    {s : Global.Finder.Slots (Axes T I)} {H : Finset (Axes T I)}
    {B : Matrix (Axes T I) (Axes T I) K} (live : Finset T) {goal n m w : ℕ},
    Compressed.Shape s H → goal^40 ≤ n^7 →
    Alt (rearrange s B) → (∀ d, Reg (rearrange s B) (axes ∅ d) → d = ∅) →
    0 < goal → goal ≤ n → 1 + Fintype.card T + 2*Fintype.card (Axes T I) ≤ n →
    n ≤ m^2 → goal ≤ w^2 →
    ∃ t d g, Task.Under (p.task tt ll n s H) (rearrange s B,live,goal) (t,d)
      (budget (fee c ε n) n m w (Shelf.charged s.track s.hub H d).card) ∧
      Query.Selected (rearrange s B) live goal t d g

theorem uniform (sw : BandInput.Swift.Available ω) (h : 0 < ε) :
    ∃ p c, Uniform p c ε := by
  obtain ⟨r,v⟩ := Format.fine h
  obtain ⟨y,C,L,e,a⟩ := Blueprint.exists_valid v.1
  exact ⟨catalog ω y,y.constant C L ε,Epoch.Schedule.positive ..,det sw y,
    by
      intro T I K _ _ _ _ _ _ tt ll s H B live G n m w
      exact served sw h y (Blueprint.fine_from h v e) a tt ll live⟩

end Mounted

end
end FastLDMI.Blocking.Tree.Tier.Wide
