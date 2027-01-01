import FastLDMI.Window.Canopy.Slack

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Canopy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {a : Bed V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' : List V}
/-- The raw table is an overlay. At each ordinary hub the inverse row
operation exposes all contacts between the children of that hub. -/
inductive Deep (Y : Tier.Bin V K) (order : List V) :
    ℕ → Finset V → V → Twig V K → Matrix V V K → Prop where
  | zero {C h p X} : Deep Y order 0 C h p X
  | closed {d C h p X} (idle : Guarded Y (· ∈ C) h p) : Deep Y order d C h p X
  | fork {d C h l f a c X}
      (row : Foil.Row C h f)
      (rank : Crown.Ranked order C a.m h a.q f)
      (cells : Tier.Trial.EqualOn (· ∈ C) a.B
        (remainder a.m ((fan h f)ᵀ * X * fan h f)))
      (kids : ∀ i ∈ C, Deep Y order d (Crown.part C a.m i)
        (a.m i) (c (a.m i)) ((fan h f)ᵀ * X * fan h f)) :
      Deep Y order (d+1) C h (.fork l f a c) X

namespace Deep
variable (u : Deep Y order d C h p X)
include u

theorem lower (s : b ≤ d) : Deep Y order b C h p X := by
  induction u generalizing b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero s; exact .zero
  | closed e => exact .closed e
  | fork r t e _ ih =>
    cases b with
    | zero => exact .zero
    | succ b => exact .fork r t e fun i p => ih i p (Nat.le_of_succ_le_succ s)

theorem reorder (e : Crown.Whole C J) :
    Deep Y (OrderTape.sortBy J order) d C h p X := by
  induction u with
  | zero => exact .zero
  | closed f => exact .closed f
  | fork r t p _ ih =>
    refine .fork r (t.keep e r.member) p (fun i a => ih i a ?_)
    exact fun k m j n => e k (Crown.inside m) j (Crown.inside n)

omit u in
theorem equal_mask (e : Tier.Trial.EqualOn (· ∈ C) X Z) (m : V → V) :
    Tier.Trial.EqualOn (· ∈ C) (remainder m X) (remainder m Z) := by
  intro i j p q
  by_cases z : m i = m j
  · rw [remainder_between _ _ _ _ z,remainder_between _ _ _ _ z]
  simp only [remainder,sub_apply,diagonal_out z,e i j p q]

theorem same (e : Tier.Trial.EqualOn (· ∈ C) X Z) : Deep Y order d C h p Z := by
  induction u generalizing Z with
  | zero => exact .zero
  | closed f => exact .closed f
  | fork r t p _ ih =>
    have v := e.change (confine r.member r.supported)
    refine .fork r t (fun i j a b => (p _ _ a b).trans (equal_mask v _ i j a b)) ?_
    exact fun i a => ih i a (v.weaken fun _ t => Crown.inside t)

theorem external (a : Disjoint C D) (w : Tier.Trial.Confined (· ∈ D) A) :
    Deep Y order d C h p (Aᵀ * X * A) := by
  apply u.same
  have e : Tier.Trial.EqualOn (· ∈ C) X X := fun _ _ _ _ => rfl
  have m := e.skip (fun _ h t => disjoint_left.mp a h t) w
  exact fun i j s t => (m _ _ s t).symm

end Deep

end Canopy

end
end FastLDMI.Gliding
