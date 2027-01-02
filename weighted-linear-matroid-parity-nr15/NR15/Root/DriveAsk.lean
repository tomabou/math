import NR15.Root.DriveSetup

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Drive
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

open Haul
variable {a₀' : Place I F} {p' q' : ℕ} {p₃ q₃ p₄ q₄ k₂ lim : ℕ} {x₂ x₃ : Stroll.Place I F}

variable (f₀ : Setup K h ρ ι χ U W N permit v a₀' a p' q' kit level ε X r k₁)

    (f₁ : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
    (run : Running kit level (panel a₀'.c) (ink v a₀'.c) cache)
include f₀ f₁
theorem Setup.overlay : Gate.Rates (plan kit) (ink v b₀.c) ε k₁ level.τ :=
  ⟨f₀.rates.frame,f₀.rates.heap,f₀.rates.sq,f₀.rates.size⟩

theorem Setup.build :
    v.1.2 + mass b₀.c + 1 ≤ Gate.Track.overhead (plan kit) := by
  unfold Gate.Track.overhead
  have y := (f₀.size f₁).sum
  have z := f₀.space.1
  rw [Nat.mul_add,Nat.mul_two];omega

include run

theorem Setup.ask (δ : 0 < ε) :
    ∃ P i m rep n, Reply kit a₀' b₀ v (p'+p₀) (q'+q₀) P i rep m ∧
      (question F k₁ δ).Runs
        (query (bundle kit (panel a₀'.c) v) cache b₀.c b₀.d (p'+p₀) (q'+q₀))
        (rep,retry kit (panel a₀'.c) cache rep) n ∧
      (n:ℝ) + escrow kit level cache m ≤ balance kit level v a₀'.c cache +
        search (plan kit) v.1.1.1 P level.τ
          (1 + 8*Stroll.toll (rate (plan kit)) (p'+p₀) (q'+q₀)) + 1 := by
  obtain ⟨P,i,m,rep,T,q,f,y,s⟩ := run.renewable f₀.context (f₀.frame f₁) (f₀.overlay f₁) δ
  have u := (show Gate.Track.overhead (plan kit) ≤ ⌈T⌉₊ by exact_mod_cast y.trans (Nat.le_ceil T))
  refine ⟨P,i,m,rep,⌈T⌉₊,q,run_question ((f₀.build f₁).trans u) f (Nat.le_ceil T)
    (run.retry_time.trans u),?_⟩
  rw [aim_meter] at s
  have t := Nat.ceil_lt_add_one (le_trans (by positivity) y)
  change (⌈T⌉₊:ℝ) + escrow kit level cache m ≤ potential kit level (panel a₀'.c) (ink v a₀'.c) cache +
    search (plan kit) (ink v b₀.c) P level.τ (1+8*Stroll.toll (rate (plan kit)) (p'+p₀) (q'+q₀)) + 1
  linarith only [s,t]

end NR15.Root.Drive
