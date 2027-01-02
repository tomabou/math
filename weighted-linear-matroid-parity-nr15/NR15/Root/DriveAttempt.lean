import NR15.Root.DriveExtras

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

abbrev Metered (F : Type) := Pulse F × ℕ × ℕ
abbrev Asking (F : Type) := (Ask F × ℕ) × ℕ × ℕ
def offset (x : Asking F) : Ask F :=
  let y := x.1.1
  (y.1,y.2.1,x.2.1+y.2.2.1,x.2.2+y.2.2.2)
def live (x : Metered F) := Haul.active x.1
def attempt (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) (k : ℕ) :
    Job F (Metered F) (Metered F) :=
  ((stint δ J).along (fun x : Metered F => waiting x.1) (by circuit)).seq <|
    (Job.step (fun x : Metered F × Stroll.Span F =>
      ((send x.1.1 x.2,x.1.1.2.1),x.1.2)) (by circuit)).seq <|
      ((question F k δ).along offset (by circuit)).seq <|
        Job.step (fun x => (respond x.1.1.1 x.1.1.2 x.2,x.1.2)) (by circuit)
variable {rep' : Gate.Horizon.Report F}
theorem run_beat
    (z : (stint δ J).Runs ((v,rate (plan kit),lim),Stroll.span c d₀ p₀ q₀)
      (Stroll.span c' d₁ p₁ q₁) n)
    (u : (question F k₁ δ).Runs (posed kit B v cache c' d₁ (p'+p₁) (q'+q₁))
      (rep,retry kit B cache rep) m) :
    (attempt δ J k₁).Runs
      (pulse (posed kit B v cache c d₀ p₀ q₀) lim true rep',p',q')
      (respond (posed kit B v cache c' d₁ p₁ q₁) lim (rep,retry kit B cache rep),p',q')
      (n+m) := by
  let x := pulse (posed kit B v cache c d₀ p₀ q₀) lim true rep'
  let y := posed kit B v cache c' d₁ p₁ q₁
  have d := (stint δ J).pos z
  exact ⟨((x,p',q'),Stroll.span c' d₁ p₁ q₁),⟨rfl,(stint δ J).mono z (Nat.le_add_right _ _)⟩,
    ((y,lim),p',q'),⟨rfl,by omega⟩,(((y,lim),p',q'),(rep,retry kit B cache rep)),
    ⟨rfl,(question F k₁ δ).mono u (Nat.le_add_left _ _)⟩,rfl,by omega⟩

theorem correct (f : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
    (x : a.d = Marks.blank a.c) (y : Reply kit a₀' b₀ v p₁ q₁ P i rep m) :
    decision rep = i := by
  rcases classify y with ⟨rfl,_⟩|⟨j,t,rfl,_⟩
  · rw [y.result];rfl
  have p : Gate.tests a.d.1 ≤ j := by rw [x];exact Nat.zero_le _
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rg,b,q,s,_⟩ := f.choose p t
  obtain ⟨_,_,_,k⟩ := rg.find b q
  rw [y.result,(k.transfer s.motion.stride.past).result]

theorem again_at (f₁ : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
    (x : a.d = Marks.blank a.c) (q : Reply kit a₀' b₀ v p₁ q₁ P i rep m) :
    again (posed kit B v cache b₀.c b₀.d p₀ q₀) rep = true ↔ i = 0 ∧ b₀.S ≠ ∅ := by
  change (decide (decision rep = 0) && decide (0 < (deck b₀.c).1.1)) = true ↔ _
  simp [Drive.correct f₁ x q,←spent_out f₁.stop,Nat.pos_iff_ne_zero]

end NR15.Root.Drive
