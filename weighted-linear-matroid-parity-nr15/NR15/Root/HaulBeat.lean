import NR15.Root.HaulPulse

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

variable {rep' : Gate.Horizon.Report F} {state : Ask F}

def posed (kit : Kit) (B : Gate.Board) (v : Desk F) (cache : Cache F)
    (c : Canvas F) (d : Diary F) (p q : ℕ) : Ask F :=
  query (bundle kit B v) cache c d p q
theorem run_beat
    (z : (stint δ J).Runs ((v,rate (plan kit),lim),Stroll.span c d₀ p₀ q₀)
      (Stroll.span c' d₁ p₁ q₁) n)
    (u : (question F k₁ δ).Runs (posed kit B v cache c' d₁ p₁ q₁)
      (rep,retry kit B cache rep) m) :
    (beat δ J k₁).Runs
      (pulse (posed kit B v cache c d₀ p₀ q₀) lim true rep')
      (respond (posed kit B v cache c' d₁ p₁ q₁) lim (rep,retry kit B cache rep)) (n+m) := by
  let x := pulse (posed kit B v cache c d₀ p₀ q₀) lim true rep'
  let y := posed kit B v cache c' d₁ p₁ q₁
  have d := (stint δ J).pos z
  exact ⟨(x,Stroll.span c' d₁ p₁ q₁),⟨rfl,(stint δ J).mono z (Nat.le_add_right _ _)⟩,
    (y,lim),⟨rfl,by omega⟩,((y,lim),(rep,retry kit B cache rep)),
    ⟨rfl,(question F k₁ δ).mono u (Nat.le_add_left _ _)⟩,rfl,by omega⟩

theorem again_at (f₁ : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
    (x : blank a) (q : Reply kit a b₀ v p₀ q₀ P i rep m) :
    again (posed kit B v cache b₀.c b₀.d p₀ q₀) rep = true ↔ i = 0 ∧ b₀.S ≠ ∅ := by
  change (decide (decision rep = 0) && decide (0 < (deck b₀.c).1.1)) = true ↔ _
  simp [correct f₁ x q,←spent_out f₁.stop,Nat.pos_iff_ne_zero]

theorem stop_at (z : again state rep ≠ true) (lim : ℕ) :
    respond state lim (rep,cache) = pulse state (2*lim) false rep := by
  simp [respond,Bool.eq_false_iff.mpr z]

theorem repeat_at (z : again (posed kit B v cache c d₀ p₀ q₀) rep = true) (lim : ℕ) :
    respond (posed kit B v cache c d₀ p₀ q₀) lim (rep,cache') =
      pulse (posed kit B v cache' c d₀ p₀ q₀) (2*lim) true rep := by
  simp [respond,z]
  rfl

end NR15.Root.Haul
