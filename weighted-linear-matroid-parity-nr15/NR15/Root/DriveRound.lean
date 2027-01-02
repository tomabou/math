import NR15.Root.DriveAttempt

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

    (f₂ : Paused K h ρ ι χ U W N permit v kit a b₀ p₀ q₀ lim)
    (f₁ : Route K h ρ ι χ U W N permit v (rate (plan kit)) lim p₀ q₀ b₀ x₁ p₁ q₁)

variable (run₀ : Running kit level (panel a₀'.c) (ink v a₀'.c) cache)
include f₀ f₂ run₀
theorem Setup.beat (δ : 0 < ε) (sound : TF.Sound F J) (rep : Gate.Horizon.Report F) :
    ∃ x p₁ q₁ P i rep' m n,
      Route K h ρ ι χ U W N permit v (rate (plan kit)) lim p₀ q₀ b₀ x p₁ q₁ ∧
      Reply kit a₀' x v (p'+(p₀+p₁)) (q'+(q₀+q₁)) P i rep' m ∧
      (attempt δ J k₁).Runs (pulse (pace kit v a₀' b₀ p₀ q₀ cache) lim true rep,p',q')
        (respond (pace kit v a₀' x (p₀+p₁) (q₀+q₁) cache) lim
          (rep',retry kit (panel a₀'.c) cache rep'),p',q') n ∧
      (n:ℝ) + escrow kit level cache m ≤ balance kit level v a₀'.c cache +
        amount kit level v X (p'+(p₀+p₁)) (q'+(q₀+q₁)) P := by
  obtain ⟨x,u,s,y,r₀⟩ := Stroll.walk δ sound f₂.history.stop
    (f₀.desk.thin f₂.history.motion.sub) f₂.bounded
  have w := f₂.history.trans y.path
  obtain ⟨P,i,m,out,z,d,z₁,t⟩ := f₀.ask w run₀ δ
  refine ⟨x,u,s,P,i,out,m,_,y,d,Drive.run_beat r₀ z₁,?_⟩
  have q := search_amount (level:=level) (P:=P) (X:=X) (f₀.size w) f₀.space.1
    ((Nat.le_add_left u p₀).trans (Nat.le_add_left _ p')) ((Nat.le_add_left s q₀).trans (Nat.le_add_left _ q'))
  rw [Nat.cast_add]
  unfold Haul.cost at q
  linarith only [t,q]

end NR15.Root.Drive
