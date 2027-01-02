import NR15.Root.StrollCut

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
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


variable {a b₀ a₁' a₂' : Place I F}

abbrev Rate := ℕ × ℕ
def toll (f : Rate) (p q : ℕ) := f.1*p + f.2*q
theorem toll_add (f : Rate) (p q r s : ℕ) :
    toll f (p+r) (q+s) = toll f p q + toll f r s := by
  unfold toll;ring
theorem toll_mono (f : Rate) (p : p₀ ≤ p₁) (q : q₀ ≤ q₁) :
    toll f p₀ q₀ ≤ toll f p₁ q₁ :=
  Nat.add_le_add (Nat.mul_le_mul_left _ p) (Nat.mul_le_mul_left _ q)

abbrev Span (F : Type) := Slate F × ℕ × ℕ
def span (c : Canvas F) (d : Diary F) (p q : ℕ) : Span F := ((c,d),p,q)
abbrev Plan (F : Type) := Desk F × Rate × ℕ
abbrev Track (F : Type) := Plan F × Span F × Bool
def jump (v : Desk F) (rate : Rate) (t : ℕ)
    (c : Canvas F) (d : Diary F) (p q : ℕ) (b : Bool) : Track F :=
  ((v,rate,t),span c d p q,b)
def more (x : Track F) := x.2.2 && decide (0 < (deck x.2.1.1.1).1.1)
def fits (x : Track F) (k : Look) :=
  decide (toll x.1.2.1 (x.2.1.2.1+k.1.1) (x.2.1.2.2+k.2.2) ≤ x.1.2.2)

def forward (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Track F) (Track F) :=
  ((examine F).along (fun x => (x.1.1,x.2.1.1.1)) (by circuit)).seq <|
    Job.toggle (fun x => fits x.1 x.2) (by circuit)
      (((act δ J).along (fun x =>
        ((x.1.1.1,x.1.2.1.1.1),x.1.2.1.1.2,x.2)) (by circuit)).seq <|
        Job.step (fun x => (x.1.1.1,(x.2,x.1.1.2.1.2.1+x.1.2.1.1,x.1.1.2.1.2.2+x.1.2.2.2),true))
          (by circuit))
      (Job.step (fun x => (x.1.1,x.1.2.1,false)) (by circuit))

def stint (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Plan F × Span F) (Span F) :=
  (Job.step (fun x : Plan F × Span F => ((x.1,x.2,true),Cargo.cap x.2.1.1+1)) (by circuit)).seq <|
    ((forward δ J).loop more (by circuit)).seq <|
      Job.step (fun x => x.2.1) (by circuit)

end NR15.Root.Stroll
