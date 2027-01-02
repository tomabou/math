import NR15.Ridge.With

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}

namespace Bump
variable (g : Bump a b δ)
include g

theorem inside (p : ∀ i, b.pin (b.pin i) = b.pin i) (l : d ≤ high b i) :
    b.pin (tip b d i) = b.pin i := by
  by_cases e : d < δ i
  · have m := g.one i
    rw [show d = 0 by omega]
    exact p i
  rw [g.height] at l
  rw [← Nat.sub_add_cancel (le_of_not_gt e),g.marks i (d-δ i) (by omega)]
  exact g.below (by omega)

theorem under (g₁ : d ≤ high a i) (g₂ : d + δ i ≤ high b j)
    (u : tip b (d + δ i) j = tip a d i) (p : ∀ i, b.pin (b.pin i) = b.pin i) : δ j = δ i := by
  exact g.upper _ _ ((g.inside p g₂).symm.trans (by rw [u,g.below g₁]))

theorem scope (p : ∀ i, b.pin (b.pin i) = b.pin i) (g₁ : d ≤ high a i) :
    zone b (d+δ i) i = zone a d i := by
  ext j
  simp only [zone,Set.mem_ofPred,g.marks _ _ g₁]
  constructor
  · rintro ⟨l,u⟩
    have w := g.under g₁ l u p
    rw [g.height,w] at l
    have f := Nat.le_of_add_le_add_right l
    exact ⟨f,by rwa [← w,g.marks _ _ f] at u⟩
  rintro ⟨l,u⟩
  have w : δ j = δ i := g.upper _ _ (by rw [← g.below l,u,g.below g₁])
  rw [← w,g.height,g.marks _ _ l]
  exact ⟨Nat.add_le_add_right l _,u⟩

end Bump

namespace Swap
variable (w₀ : Swap a b c δ μ)
include w₀

theorem zone_eq (l : d ≤ high a i) (h : d + δ i = t + μ i) :
    t ≤ high b i ∧ zone a d i = zone b t i ∧ tip a d i = tip b t i := by
  have m : t ≤ high b i := by
    have y := (w₀.up.height i).symm.trans (w₀.down.height i)
    omega
  exact ⟨m,by rw [← w₀.up.scope w₀.fixed l,h,w₀.down.scope w₀.fixed m],
    by rw [← w₀.up.marks _ _ l,h,w₀.down.marks _ _ m]⟩

theorem same (l : d ≤ high a i) (z : j ∈ zone a d i) :
    δ j = δ i ∧ μ j = μ i := by
  have g : c.pin j = c.pin i := by rw [← w₀.up.below z.1,z.2,w₀.up.below l]
  exact ⟨w₀.up.upper _ _ g,w₀.down.upper _ _ g⟩

theorem height (i : Fin n) : high a i+δ i = high b i+μ i :=
  (w₀.up.height i).symm.trans (w₀.down.height i)

theorem at_top (h : d + δ i < μ i) : d = 0 ∧ δ i = 0 ∧ μ i = 1 := by
  have m := w₀.down.one i
  omega

end Swap


end NR15.Ridge
