import NR15.Tier.SzOffset
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}

/-- An inequality together with the event forced in the equality case. -/
def Holds (fire : Prop) (x : ℤ) := 0 ≤ x ∧ (x = 0 → fire)
theorem Holds.add {x y : ℤ} (a : Holds fire x) (w : 0 ≤ y) : Holds fire (x+y) :=
  ⟨add_nonneg a.1 w,fun e => a.2 (by have := a.1;omega)⟩
theorem Holds.shift {x y : ℤ} (a : Holds fire x) (w : x ≤ y) : Holds fire y :=
  ⟨a.1.trans w,fun e => a.2 (by have := a.1;omega)⟩

structure Protected (g : Guide E) (B : Matrix I I F) (c : I → F) (p : I → ℤ)
    (α : ℤ) (d₀ : ℕ) (fire : Prop) : Prop where
  source : ∀ i, c ⬝ᵥ g.vec i ≠ 0 →
    Holds (fire ∨ 0 ≤ -1 + g.velocity i) (α + p i + (d₀:ℤ)*(-1 + g.velocity i))
  cross : ∀ i j, g.point i ≠ g.point j → g.vec i ⬝ᵥ B *ᵥ g.vec j ≠ 0 →
    Holds (fire ∨ 0 ≤ g.velocity i + g.velocity j)
      (p i + p j + (d₀:ℤ)*(g.velocity i + g.velocity j))

theorem Protected.of_safe {lim : I → ℕ} (v : g.Safe B c p α lim d₀)
    (q : g.Event B c p α lim d₀ → fire) : Protected g B c p α d₀ fire := by
  refine ⟨fun i h => ⟨v.2.1 _ h,?_⟩,fun i j a h => ⟨v.2.2 _ _ a h,?_⟩⟩
  · intro e
    exact or_iff_not_imp_right.mpr fun n =>
      q (.inr (.inl ⟨i,h,not_le.mp n,e⟩))
  intro e
  exact or_iff_not_imp_right.mpr fun n =>
    q (.inr (.inr ⟨i,j,a,h,not_le.mp n,e⟩))

theorem Protected.down (u : Protected g B c p α d₀ fire) (a : g.active i)
    (b : c ⬝ᵥ g.vec i ≠ 0) : Holds fire (α + p i - 2*d₀) := by
  have m := u.source i b
  rw [(g.falls _).mpr a] at m
  norm_num at m
  convert m using 1
  ring

theorem Protected.lower (u : Protected g B c p α d₀ fire) (a : g.active i)
    (b : g.velocity j ≤ 0) (q : g.point i ≠ g.point j) (z : g.vec i ⬝ᵥ B *ᵥ g.vec j ≠ 0) :
    Holds fire (p i+p j+(d₀:ℤ)*(-1+g.velocity j)) := by
  have m := u.cross i j q z
  rw [(g.falls _).mpr a,or_iff_left (show ¬0 ≤ -1+g.velocity j by omega)] at m
  exact m

theorem Protected.both (u : Protected g B c p α d₀ fire) (a : g.active i)
    (b : g.active j) (q : g.point i ≠ g.point j) (z : g.vec i ⬝ᵥ B *ᵥ g.vec j ≠ 0) :
    Holds fire (p i+p j-2*d₀) := by
  have v := (g.falls _).mpr b
  have m := u.lower a (by rw [v];decide) q z
  rw [v] at m
  convert m using 1
  ring

end NR15.Petal
