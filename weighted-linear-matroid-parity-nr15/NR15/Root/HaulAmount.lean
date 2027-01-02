import NR15.Root.HaulBeat

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Haul
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}


variable {a b₀ a₁' a₂' : Stroll.Place I F}

open Stroll WP.Wire
variable {kit : Gate.Track.Kit} {level : Gate.Track.Level} {u₀ : Gate.Spec}
    {cache cache' : Gate.Track.Cache F} {rep : Gate.Horizon.Report F}
    {D' : Port.Factors F} {β : Bool}

open Gate.Track
variable {k₁ : ℕ} {ω₁ : ℝ} {x₁ : Stroll.Place I F}

variable {p₃ q₃ p₄ q₄ k₂ lim : ℕ} {x₂ x₃ : Stroll.Place I F}

def amount (kit : Kit) (level : Level) (v : Desk F) (X p q : ℕ) (P : Finset ℕ) :=
  ((4*Gate.tall (plan kit) + work v.1.2 X p q + 4:ℕ):ℝ) +
    Gate.Track.search (plan kit) v.1.1.1 P level.τ (1+8*cost kit p q)

theorem work_step (h : p₀ ≤ p₁) (g : q₀ ≤ q₁) : work m X p₀ q₀ ≤ work m X p₁ q₁ :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ g)))

theorem cost_step (kit : Kit) (h : p₀ ≤ p₁) (g : q₀ ≤ q₁) :
    cost kit p₀ q₀ ≤ cost kit p₁ q₁ := toll_mono _ h g

theorem amount_step (e : Context kit level) (p : p₀ ≤ p₁) (q : q₀ ≤ q₁)
    (b : P.card ≤ P'.card) :
    amount kit level v X p₀ q₀ P ≤ amount kit level v X p₁ q₁ P' := by
  have h := work_step (m:=v.1.2) (X:=X) p q
  have d := cost_step kit p q
  have z := Gate.Horizon.cash_nonneg (plan kit) e.one
  unfold amount Gate.Track.search Gate.Horizon.spent Gate.Horizon.single Gate.Horizon.bonus
    Gate.Horizon.pledge
  gcongr

theorem amount_nonneg (e : Context kit level) :
    0 ≤ amount kit level v X p₀ q₀ P := by
  have z := Gate.Horizon.cash_nonneg (plan kit) e.one
  unfold amount Gate.Track.search Gate.Horizon.spent Gate.Horizon.single Gate.Horizon.bonus
    Gate.Horizon.pledge Gate.Horizon.shift
  positivity

theorem search_amount (s : Size (plan kit) c d₀)
    (p : v.1.2 ≤ Gate.tall (plan kit)) (f : p₀ ≤ p₁) (g : q₀ ≤ q₁) :
    ((Stroll.extra v.1.2 c + work v.1.2 X p₀ q₀ + 1:ℕ):ℝ) +
      (Gate.Track.search (plan kit) v.1.1.1 P level.τ (1+8*cost kit p₁ q₁) + 1) ≤
      amount kit level v X p₁ q₁ P := by
  have h : Stroll.extra v.1.2 c + work v.1.2 X p₀ q₀ + 1 + 1 ≤
      4*Gate.tall (plan kit) + work v.1.2 X p₁ q₁ + 4 := by
    unfold Stroll.extra
    have := spent_le c
    have := s.sum
    have := work_step (m:=v.1.2) (X:=X) f g
    omega
  rw [add_comm _ (1:ℝ),←add_assoc,←Nat.cast_add_one]
  exact add_le_add (Nat.cast_le.mpr h) le_rfl

end NR15.Root.Haul
