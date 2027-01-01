import FastLDMI.Window.Layering.Queue

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
theorem guarded (u : Skin P Y x) (a : ∀ i, i ∈ roots ↔ Ample Y R x i)
    (r : Closed x.m R) (p : x.m i ∉ roots) :
    ¬R i ∨ Guarded Y (clan x.m i) (x.m i) (x.nodes (x.m i)) := by
  by_cases q : R i
  · right; by_contra n
    apply p
    apply (a _).mpr
    refine ⟨u.fixed i,(r (u.fixed i)).mpr q,?_⟩
    rwa [show clan x.m (x.m i) = clan x.m i by unfold clan; rw [u.fixed]]
  exact .inl q

theorem before (u : Skin P Y x) (a : ∀ i, i ∈ roots ↔ Ample Y R x i)
    (r : Closed x.m R) (v : ∀ i, Before n Y R x i (d+1)) :
    ∀ i, Before n Y R x i (levels x.m roots d i) := by
  intro i; unfold levels; split
  · exact v i
  exact (v i).limit (guarded u a r (by assumption)) _

theorem after (u : Skin P Y x) (a : ∀ i, i ∈ roots ↔ Ample Y R x i)
    (r : Closed x.m R) (w : Reshape P Y R x y A)
    (v : ∀ i, After n Y R y order X i (levels x.m roots d i)) :
    ∀ i, After n Y R y order X i (d+1) := by
  intro i
  have e := v i
  unfold levels at e
  split at e
  · exact e
  exact w.finish e (guarded u a r (by assumption)) _

namespace Next
variable (a : Next P Y R x z roots C h l f)
include a

theorem high (p : i ∈ C) (d : ℕ) : levels x.m (h::roots) d i = d+1 :=
  if_pos (a.live _ p)

theorem low (p : i ∈ C) (d : ℕ) : levels z.m roots d i = d := if_neg (a.past _ p)

theorem same (p : i ∉ C) (d : ℕ) : levels x.m (h::roots) d i = levels z.m roots d i :=
  if_congr (a.away p) rfl rfl

theorem entering (v : ∀ i, Before n Y R x i (levels x.m (h::roots) d i)) :
    ∀ i, Before n Y R z i (levels z.m roots d i) := by
  intro i
  by_cases p : i ∈ C
  · have t := v h
    rw [a.high a.step.left] at t
    rw [a.low p]; exact open_next a.step t p (a.active _ p)
  rw [← a.same p]; exact (v i).sibling a.step p

theorem leaving (e : Stride.Return v b T C H h k l f g z A order order' d₀ d₁)
    (m : Mirror P Y z d₀.high A)
    (q : ∀ i, After n Y R d₀.high order d₀.stream.main i (levels z.m roots d i)) :
    ∀ i, After n Y R d₁.high order' d₁.stream.main i (levels x.m (h::roots) d i) := by
  intro i
  by_cases p : i ∈ C
  · rw [a.high p]
    exact Canopy.high e a.step m a.active p fun i y => (a.low y d) ▸ q i
  rw [a.same p]
  exact Canopy.after_sibling e p (q i)

end Next

end Layering

end
end FastLDMI.Gliding
