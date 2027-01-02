import NR15.Root.ArmReport
import NR15.Root.WireSide

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Wires
open NR15.Flag.Ordered.TF (Primary Delivery Finishes Priority priorSpan emitted)
open NR15.Root.Flag.Symbol.Sheet (Contribution)

abbrev Formula (F : Type) := Grid F × Mem ℕ × Mem ℕ
def jump (z : Formula F) (i j : ℕ) := z.1 (z.2.1 i) (z.2.2 j) / z.1 (z.2.1 j) (z.2.2 j)
def active (y : Flagged F) (i : ℕ) := odd y i = false ∧ factor y i ≠ 0

structure Honors (K : Matrix I I F) (h : I → I) (f : I → F)
    (ρ : I → ℕ) (H : Finset I) (e : I → ℕ) (χ : I → Bool)
    (price : I → ℤ) (a : ℕ) (w : Sequence I F)
    (y : Flagged F) (q : I → I → F) (z : Formula F) : Prop where
  normal : Normal K h univ f ρ w
  length : w.length + 1 = Fintype.card I
  correct : Correct e χ price a w y.1
  supports : Reach e h w y
  small : Small e χ H a w y q
  priority : Priority K h f ρ w (· ∈ H)
  index : ∀ i ∈ H, unit y (e i) < w.length
  primary : ∀ i (m : i ∈ H), Primary w i ⟨_,index i m⟩
  unique : ∀ i ∈ H, ∀ p : Fin w.length, p.val ≠ unit y (e i) → emitted w p i = 0
  row : ∀ i (m : i ∈ H), odd y (e i) = false →
    Contribution K h f w i ⟨_,index i m⟩ (q i) (factor y (e i))
  other : ∀ i ∈ H, active y (e i) → ∀ j ∈ H, q i j = 0
  color : ∀ i ∈ H, active y (e i) → Mono χ (χ i) (q i)
  amount : ∀ i ∈ H, active y (e i) → Priced price (price i) (q i)
  ratio : ∀ i ∈ H, ∀ j (m : j ∈ H), active y (e i) → active y (e j) →
    unit y (e i) < unit y (e j) →
      q i - jump z (e i) (e j) • q j ∈ priorSpan w ⟨_,index j m⟩

variable {f : I → F} {ρ : I → ℕ} {H₀ : Finset I} {e : I → ℕ} {χ : I → Bool}
    {price : I → ℤ} {a : ℕ} {w : Sequence I F}
    {y : Flagged F} {q : I → I → F} {z : Formula F}
    {i j : I} (t : Honors K h f ρ H₀ e χ price a w y q z)
include t

theorem Honors.present (m : i ∈ H₀) (d : active y (e i)) :
    Delivery w ⟨_,t.index i m⟩ i (q i) (factor y (e i)) :=
  (t.row i m d.1).present d.2

theorem Honors.finish (m : i ∈ H₀) (d : active y (e i)) : Finishes K h f w i :=
  (t.row i m d.1).final d.2

theorem Honors.change (l : i ∈ H₀) (m : j ∈ H₀)
    (g : active y (e i)) (d : active y (e j)) (p : unit y (e i) < unit y (e j))
    (x : jump z (e i) (e j) = 0) :
    ¬NR15.Flag.Ordered.Leads (priorSpan w ⟨_,t.index j m⟩) (q j) (q i) := by
  have u := t.ratio _ l _ m g d p
  rw [x,zero_smul,sub_zero] at u
  intro h
  exact (t.present m d).visible ((h.eq le_rfl).mpr u)

end Wires

end NR15.Root.Flag
