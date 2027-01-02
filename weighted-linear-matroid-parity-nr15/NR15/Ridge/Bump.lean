import NR15.Ridge.Level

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

structure Bump (a b : Deck F n) (δ : Fin n → ℕ) : Prop where
  base : Aligned a
  one : ∀ i, δ i ≤ 1
  upper : ∀ i j, b.pin i = b.pin j → δ i = δ j
  nests : ∀ i, b.pin (a.pin i) = b.pin i
  height : ∀ i, high b i = high a i + δ i
  marks : ∀ i d, d ≤ high a i → tip b (d + δ i) i = tip a d i
  values : ∀ i d, d < high a i → coeff b (d + δ i) i = coeff a d i

def Sends (a : Deck F n) (δ : Fin n → ℕ) (x y : Fin n → F) :=
  ∀ i, lower a y (δ i) i = x i

namespace Bump
variable (g : Bump a b δ)
include g

theorem below (l : d ≤ high a i) : b.pin (tip a d i) = b.pin i := by
  rw [← g.nests (tip a d i),g.base.parent _ _ l,g.nests]

theorem same (l : d ≤ high a i) : δ (tip a d i) = δ i := g.upper _ _ (g.below l)

theorem adjusted (e : Sends b δ x y) (l : d ≤ high a i) :
    lower b y (d + δ i) i = lower a x d i := by
  induction d generalizing i with
  | zero => rw [zero_add]; exact e i
  | succ d ih =>
    simp only [Nat.succ_add,lower]
    rw [g.marks i d (by omega),g.values i d l,
      ih (Nat.le_of_succ_le l)]
    have u := g.base.total i d (Nat.le_of_succ_le l)
    rw [← g.same (i:=i) (d:=d) (Nat.le_of_succ_le l),ih u]

theorem balanced (e : Sends b δ x y) (l : t ≤ high a i) :
    lower b y (high b i - t) i = lower a x (high a i - t) i := by
  rw [g.height,show high a i + δ i - t = high a i - t + δ i by omega]
  exact g.adjusted e (Nat.sub_le ..)

theorem alignedPin (g₁ : d ≤ high a i) (g₂ : d + δ i ≤ high b j)
    (u : tip b (d + δ i) j = tip a d i) (p : Aligned b) : δ j = δ i := by
  exact g.upper _ _ ((p.parent j _ g₂).symm.trans (by rw [u,g.below g₁]))

theorem region (p : Aligned b) (g₁ : d ≤ high a i) :
    zone b (d+δ i) i = zone a d i := by
  ext j
  simp only [zone,Set.mem_ofPred,g.marks _ _ g₁]
  constructor
  · rintro ⟨l,u⟩
    have w := g.alignedPin g₁ l u p
    rw [g.height,w] at l
    have f := Nat.le_of_add_le_add_right l
    exact ⟨f,by rwa [← w,g.marks _ _ f] at u⟩
  rintro ⟨l,u⟩
  have w : δ j = δ i := g.upper _ _ (by rw [← g.below l,u,g.below g₁])
  rw [← w,g.height,g.marks _ _ l]
  exact ⟨Nat.add_le_add_right l _,u⟩
end Bump


end NR15.Ridge
