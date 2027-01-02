import NR15.Span.Fall

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reach

open NR53 NR53.Front NR53.Phys NR53.Repair NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR15.Ridge NR15.Mouth NR15.Descent NR15.Handoff Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b d h k l H N R t u : ℕ}
  {p : Scale} {S E C U V : Set (Fin n)} {i j m : Fin n}
  {a a₀ a₁ a₂ : Deck F n} {f : Mem Bool} {z z' : Cabinet F}
  {g g' : Fin n → Fin n} {χ : Fin n → Bool} {L L₁ L₂ : List (Stroke F n)}
  {Y : Type} {q : Fin n → Y} {G D : Matrix (Fin n) (Fin n) F}
  {X₀ K : Type} [Fintype X₀] [Fintype K] {B : Family F (Fin n) X₀} {A : Hubs B K}
  {P : K → FamilyOut F (Fin n)} {w : Look A z P} {e : Stroke F n}
  {π σ : Fin n → ℤ}
variable {δ μ : Fin n → ℕ} {φ : Set (Fin n) → ℕ}
variable {zs : List (Cabinet F)} {v : Grid F} {G₀ G₁ G₂ : Matrix (Fin n) (Fin n) F}
open NR15.Bank
variable {X : Type} {g₀ : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
  {pg : Bank.Page} {o : ℕ} {b₀ b₁ b₂ : Bank.New F n} {m₀ : Mem ℕ}
  {u₀ u₁ u₂ : Bank.Old F n} {v' : Grid F} {J : Matrix (Fin n) (Fin n) F}
  {M O : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {x : Meter.Source F n} {book : Mem Bank.Page} {k₁ k₂ t₁ t₂ d₁ d₂ j₀ j₁ j₂ j₃ : ℕ}
  {g₁ : Mem ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}
variable {s : Chain.Strip} {strips : Mem Chain.Strip} {miss : List (Fin n) → ℕ}
  {fee : ℕ}
open NR15.Balance
variable {Z : List (Fin n)}

theorem minor.process (q : Chain.Process g₀ book d k o u₁ u₀ S E t b₀ b₁ m₀ L G u)
    (e : g₀.color = x.color) (a : x.State u₁) (y : x.scale.2.2 < mass x.scale E)
    (h : m ∈ E) (v : x.load u₁ m = x.load u₀ m + t) :
    minor u₀ u₁ b₀ b₁ m L := by
  induction q with
  | single r _ c _ w => exact minor.single a r (c.trans e) y h w v
  | pair _ _ sub q₁ q₂ ih₁ ih₂ =>
    have d₀ := q₁.path.support.trans sub
    have v₁ := q₁.path
    have v₂ := q₂.path
    rw [e] at v₁ v₂
    have m' := Mouth.monotone (p:=x.scale) d₀
    have h' := d₀ h
    have u := y.trans_le m'
    obtain ⟨k,b₂⟩ := across v₂ a u h'
    have b₁ := (across v₁ k y h).2
    exact minor.join (ih₁ k y h (by omega)) (ih₂ a u h' (by omega))

theorem minor.round (a : Ascent.Round x g₀ s u₁ u₀ i t b₀ b₁ L u)
    (e : g₀.color = x.color) :
    ∃ m ∈ x.hit, m ∈ Slope.cell u₁ i ∧ minor u₀ u₁ b₀ b₁ m L := by
  obtain ⟨_,_,_,_,_,v,_,w⟩ := a.data
  obtain ⟨_,l,h⟩ := v.touches
  exact ⟨_,h,v.path.support l,minor.process w e v.live (bottom v).1 l (v.depth l).1⟩

end NR15.Reach
