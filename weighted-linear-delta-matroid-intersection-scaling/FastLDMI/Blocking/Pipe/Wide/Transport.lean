import FastLDMI.Blocking.Pipe.Wide.Board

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

inductive Transport (tt : Axis T) (ll : Axis (Axes T I)) (s : Global.Finder.Slots (Axes T I))
    (H : Finset (Axes T I)) (θ : MM.Kernels) (ω : BandInput.Swift.Reader) (X : Tools)
    (k : ℕ) (bal : Curve.Balanced d) (A : Mat (Axes T (Axes T I)) K)
    (S : Finset T) (G : ℕ) : Finset T × Finset (Axes T I) → ℕ → Prop
  | run {h o e F t} :
    (makeBoard tt ll h).value = o →
    (o.load A S).value = e →
    Execute (register ll o s H).value ω (actual d) e.g θ X k o.num bal e.A e.S e.R
      (min G (o.num+1)) F t →
    Transport tt ll s H θ ω X k bal A S G (o.unload tt ll F).value
      (Epoch.Mounted.start tt ll h o s H A S F t)

theorem Transport.unique (sw : BandInput.Swift.Available ω) {y₀ y₁ : Finset T × Finset (Axes T I)} {bal : Curve.Balanced d}
    (a : Transport tt ll s H θ ω X k bal A S G y₀ t)
    (w : Transport tt ll s H θ ω X k bal A S G y₁ m) : y₀=y₁ ∧ t=m := by
  cases a with
  | run h b u =>
    cases w with
    | run e c y =>
      obtain rfl := h.symm.trans e
      obtain rfl := b.symm.trans c
      obtain ⟨rfl,rfl⟩ := u.unique sw y
      exact ⟨rfl,rfl⟩

end Mounted

end
end FastLDMI.Blocking.Tree.Tier.Wide
