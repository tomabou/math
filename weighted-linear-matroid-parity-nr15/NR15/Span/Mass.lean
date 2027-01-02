import NR15.Span.Process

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

def debit (Z : List (Fin n)) (m : Fin n) (e : Stroke F n) (j : Fin n) :=
  if j ∈ Z then 0 else gap m e j
def debt (Z : List (Fin n)) (m : Fin n) (L : List (Stroke F n)) (j : Fin n) :=
  if j ∈ Z then 0 else loss m L j

theorem through (v : e.Valid) (a : m ∈ Z)
    (x : e.rise i = 1) (b : Volume.missed p Z (Ridge.point e.right i 0)) :
    mass p (part e.right.pin i) ≤ total p (debit Z m e) := by
  rw [← total_flag]
  apply total_le
  intro j
  by_cases u : j ∈ part e.right.pin i
  · have r : e.right.pin j = e.right.pin i := u
    have q : e.rise j = e.rise i := v.up.upper j i
      (by rw [← v.down.nests j,r,v.down.nests])
    have k : ¬∃ j ∈ Z, j ∈ part e.right.pin i := by
      simpa only [part,Ridge.point,Meter.zero] using b.2
    have h : j ∉ Z := fun t => k ⟨j,t,u⟩
    have l : m ∉ part e.right.pin j := fun t => k ⟨m,a,show e.right.pin m = e.right.pin i from
      (show e.right.pin m = e.right.pin j from t).trans r⟩
    rw [Balance.flag,ite_eq_left u,debit,ite_eq_right h,gap,ite_eq_right l,q,x]
  rw [Balance.flag,ite_eq_right u]
  exact Nat.zero_le _

theorem half (v : e.Valid) (a : m ∈ Z) (p : Scale) (S : Set (Fin n)) :
    mass p S * Volume.bare (placed p S) Z e ≤ 2 * total p (debit Z m e) := by
  unfold Volume.bare
  split
  next k =>
    obtain ⟨i,l,h⟩ := k
    have r : mass p (part e.right.pin i) ≤ total p (debit Z m e) := through (p:=placed p S) v a l h
    have y := h.1
    simp only [Ridge.point,Meter.zero] at y
    change (mass p S+1)/2 < mass p (part e.right.pin i) at y
    omega
  rw [mul_zero]
  exact Nat.zero_le _

end NR15.Reach
