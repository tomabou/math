import NR53.InitLabPeriodStationed
import NR53.InitLabPeriodScalar
import NR53.UncutThin

/-! Read one scalar from each marked base level. This projection also works on a cabinet without the contact blocks. -/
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
variable {π' : Fin n → ℤ} {M : Set (Fin n)}
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}
variable {old : Cabinet F} {z₀ : Depot F} {stepCount : ℕ}
open Phys.Bands
variable {h₀ : ℕ} {len : Mem ℕ}
namespace Bound

def PricesIn (n : ℕ) (c : Stock F) (x : Cabinet F) (len : Mem ℕ) :=
  ∀ i : Fin n, c.virtual i.val = true →
    len i.val = lengthAt (x.2 i.val) ((x.2 i.val).2.1 - 1)

def currentLengths (n : ℕ) (x : Cabinet F) :=
  tab 0 n (fun i => lengthAt (x.2 i) ((x.2 i).2.1-1))

theorem read_lengths (n : ℕ) (c : Stock F) (x : Cabinet F) :
    PricesIn n c x (currentLengths n x) :=
  fun i _ => tab_in _ _ i.isLt

theorem lengths_thin (n : ℕ) (x : Cabinet F) :
    currentLengths n (Uncut.thin x) = currentLengths n x := by
  unfold currentLengths lengthAt
  rfl

theorem paid_currentLengths (w : I → ℕ × Cabinet F) (u₁ : Budget T₀)
    (q : ∀ i, ((w i).1:ℝ) ≤ T₀ i) :
    Paid F w (fun i => currentLengths (w i).1 (w i).2) T₀ := by
  have p₁ := Fixed.var (F:=F) (X:=ℕ × Cabinet F)
  have q₀ := Fixed.var (F:=F) (X:=(ℕ × Cabinet F) × ℕ)
  have t₀ := q₀.fst.snd.snd.get q₀.snd
  exact p₁.fst.payTab (.num 0) (fixed_length t₀ (t₀.snd.fst.dec (.num 1))) w u₁ q

end Bound

end NR53.Branched.Rescan.Period
