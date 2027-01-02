import NR53.InitLabPeriodFenceWalk
import NR53.InitLabPeriodTrail
import NR53.BadgeMatch
import NR53.RealTrace

/-! The physical mark of an untouched branch retains its old tags and its recovery page. A large cut keeps only its virtual card. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}

def Stock.levels (c : Stock F) (n : ℕ) (i : Fin n) := c.mark i.val

def Retained (c : Stock F) (u z : Fin n → Pile F) (L : Set (Fin n)) :=
  ∀ i ∈ L, ∀ k < c.mark i.val, (u i).2.2 k = (z i).2.2 k

theorem Retained.trans (h : Retained c u g L) (e : Retained c g z L) :
    Retained c u z L := fun _ m k l => (h _ m k l).trans (e _ m k l)

theorem Retained.symm (h : Retained c u g L) :
    Retained c g u L := fun _ m k l => (h _ m k l).symm

structure Archived (c : Stock F) (α : Fin n → Fin m → Prop)
    (γ : Fin n → Bool) (s π : Fin n → ℤ) (z : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) (p : Fin n → ℤ) (u : Fin n → Pile F)
    (A : Tagged F (Fin n) (Fin m)) : Prop where
  pos : ∀ i ∈ L, 0 < c.mark i.val
  level : ∀ i ∈ L, c.mark i.val = (u i).2.1
  cells : Retained c u z L
  history : Past u π p j L
  tags : Badge α (unchecked F (Fin m) n) s p u j L A
  slot : ∃ R, LocalPages (c.saved j.val) (Packing.IndexStack.used c.2.2) R
    (Bands.rows γ L).card (12*(n+1)) A j L p s

inductive Stops (c : Stock F) (α : Fin n → Fin m → Prop)
    (γ : Fin n → Bool) (s π : Fin n → ℤ) (H : ℕ) (z : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) : Prop
  | pair (two : TwoAxes L) (real : ∀ i ∈ L, c.virtual i.val ≠ true)
  | kept (wide : ¬ TwoAxes L) (real : ∀ i ∈ L, c.virtual i.val ≠ true)
      (bound : (Bands.rows γ L).card + 1 ≤ H)
      (page : ∃ p u A, Archived c α γ s π z j L p u A)
  | hidden (wide : ¬ TwoAxes L) (large : ∀ i ∈ L, c.virtual i.val = true)
      (level : ∀ i ∈ L, c.mark i.val = 1)
      (saved : ∀ i ∈ L, (z i).2.2 0 = (virtualPile F i.val j.val 0).2.2 0)

def Partitioned (c : Stock F) (α : Fin n → Fin m → Prop) (γ : Fin n → Bool)
    (s : Fin n → ℤ) (H : ℕ) (x : Cabinet F) :=
  Sheltered (c.levels n) (Stops c α γ s (leafPrice n x) H (piles n x)) x

end NR53.Branched.Rescan.Period
