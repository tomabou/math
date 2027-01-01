import FastLDMI.Blocking.Pipe.Tier.Embedded

/-! The public execution includes the physical board, the classification of latches and the result mask. -/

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

def start (tt : Axis T) (ll : Axis (Axes T I)) (h : 2*ll.len+tt.len ≤ d.capacity)
    (o : Board T (Axes T I) d.capacity) (s : Slots (Axes T I)) (H : Finset (Axes T I))
    (A : Mat (Axes T (Axes T I)) K) (S : Finset T) (F : SetOf d) (t : ℕ) :=
  transportTime tt ll h o A S F t + callWith 4 + (register ll o s H).cost + sendArgs 2

inductive Transport (tt : Axis T) (ll : Axis (Axes T I)) (s : Slots (Axes T I))
    (H : Finset (Axes T I)) (θ : MM.Kernels) (π : Plan) (X : Curve.Schedule)
    (k : ℕ) (bal : Curve.Balanced d) (A : Mat (Axes T (Axes T I)) K)
    (S : Finset T) (G : ℕ) : Finset T × Finset (Axes T I) → ℕ → Prop
  | run {h o e F t} :
    (makeBoard tt ll h).value = o →
    (o.load A S).value = e →
    Execute (register ll o s H).value π (actual d) e.g θ X k o.num bal e.A e.S e.R
      (min G (o.num+1)) F t →
    Transport tt ll s H θ π X k bal A S G (o.unload tt ll F).value
      (start tt ll h o s H A S F t)

theorem Transport.unique {y₀ y₁ : Finset T × Finset (Axes T I)} {bal : Curve.Balanced d}
    (a : Transport tt ll s H θ π X k bal A S G y₀ t)
    (w : Transport tt ll s H θ π X k bal A S G y₁ m) : y₀=y₁ ∧ t=m := by
  cases a with
  | run h b u =>
    cases w with
    | run e c y =>
      obtain rfl := h.symm.trans e
      obtain rfl := b.symm.trans c
      obtain ⟨rfl,rfl⟩ := u.unique y
      exact ⟨rfl,rfl⟩

theorem start_price (h : 2*ll.len+tt.len ≤ d.capacity) (o : Board T (Axes T I) d.capacity)
    (s : Slots (Axes T I)) (H : Finset (Axes T I)) (A : Mat (Axes T (Axes T I)) K)
    (S : Finset T) (F : SetOf d) :
    start tt ll h o s H A S F t ≤ 2000*(d.capacity+1)^2+t := by
  have u := transport_price (t:=t) h o A S F
  have i := (register_spec ll o s H).2
  have m := Nat.mul_le_mul_left (150*(d.capacity+1)) (show ll.len+1 ≤ d.capacity+1 by omega)
  unfold start
  have r : callWith 4 + sendArgs 2 ≤ 100 := by decide
  ring_nf at u i m ⊢
  omega

end Mounted
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
