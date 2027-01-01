import FastLDMI.Blocking.Pipe.Wide.Allowance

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

def task (ω : BandInput.Swift.Reader) (y : Blueprint) (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Global.Finder.Slots (Axes T I)) (H : Finset (Axes T I)) :
    Arms.Query.Ordinary T (Axes T I) K :=
  fun input out time =>
    let G := input.2.2
    ∃ (edge : Slots) (k : ℕ) (bal : Curve.Balanced edge.area) (t : ℕ),
      (y.install n G).value = (edge,k) ∧
      Transport tt ll s H y.kit.kernels ω edge.tools k bal
        input.1 input.2.1 G out t ∧ time = y.prep n G + t

def catalog (ω : BandInput.Swift.Reader) (y : Blueprint) : Compressed.Catalog :=
  ⟨task ω y⟩

theorem det (sw : BandInput.Swift.Available ω) (y : Blueprint)
    (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Global.Finder.Slots (Axes T I)) (H : Finset (Axes T I)) :
    Task.Deterministic (task ω y (K:=K) tt ll n s H) := by
  rintro input u v m n ⟨e,k,b,j,h,t,rfl⟩ ⟨e',k',b',l,h',q,rfl⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h.symm.trans h')
  obtain ⟨rfl,rfl⟩ := t.unique sw q
  exact ⟨rfl,rfl⟩

end Mounted

end
end FastLDMI.Blocking.Tree.Tier.Wide
