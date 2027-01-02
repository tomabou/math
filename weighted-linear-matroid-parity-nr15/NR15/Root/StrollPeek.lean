import NR15.Root.StrollProfile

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
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}

abbrev Survey := (ℕ × Bool) × ℕ
abbrev NameList := Stack × Mem Bool × Mem ℕ
def useMap (x : NameList) (f : Mem ℕ) :=
  ((center x.1 x.2.2,decide (f (center x.1 x.2.2) = x.1.1)),
    (Spine.picked x.1 (heavy x.2.1 f)).1)
theorem quick_profile :
    Quick F (fun x : NameList => x.1.1) (fun x => profile x.1 x.2.1 x.2.2) := by
  let X := NameList × Mem ℕ
  have q : Quick F (fun x : X => x.1.1.1)
      (fun x => Spine.picked x.1.1 (heavy x.1.2.1 x.2)) :=
    Stack.paid_take _ (by circuit)
      (show Fixed F (fun x : X × ℕ => heavy x.1.1.2.1 x.1.2 x.2) by circuit)
      (Quick.unit _) (fun _ => le_add_of_nonneg_right zero_le_one)
  have z : Quick F (fun x : X => x.1.1.1) (fun x => useMap x.1 x.2) :=
    Quick.pair (Quick.fixed _ (by circuit))
      (q.step (g:=fun y : X × Stack => y.2.1) (Quick.fixed _ (by circuit)))
  exact (quick_counts.compose (show Fixed F (fun x : NameList => (x.1,x.2.2)) by circuit)).step z

abbrev Look := Stack × Survey
def peek (v : Desk F) (c : Canvas F) : Look :=
  let s := take c
  (s,profile s v.2.1 v.2.2.1)

def examine (F : Type) [Field F] [DecidableEq F] : Job F (Desk F × Canvas F) Look :=
  ((Job.fast _ _ quick_take).along Prod.snd (by circuit)).seq <|
    ((Job.fast _ _ quick_profile).along
      (fun x => (x.2,x.1.1.2.1,x.1.1.2.2.1)) (by circuit)).seq <|
    Job.step (fun x => (x.1.2,x.2)) (by circuit)

theorem run_examine (v : Desk F) (c : Canvas F) :
    (examine F).Runs (v,c) (peek v c) (touched c+(take c).1+1) :=
  ⟨((v,c),take c),⟨rfl,rfl,Nat.succ_le_succ (Nat.le_add_right _ _)⟩,
    (((v,c),take c),(peek v c).2),⟨rfl,rfl,Nat.succ_le_succ (Nat.le_add_left _ _)⟩,
    rfl,Nat.succ_pos _⟩

end NR15.Root.Stroll
