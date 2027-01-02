import NR15.Root.CargoDivide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Marks
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo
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

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {a : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

abbrev Diary (F : Type) := Gate.Tape × Mem (Canvas F)
def blank (c : Canvas F) : Diary F :=
  (Gate.tape 0 0 (fun _ => ((0,false),0)) 0 (fun _ => Gate.event 0 0 0 0),fun _ => c)

def atEnd (p : Mem Bool) (t z k : ℕ) (s : Stack) (j : ℕ) : Gate.Target :=
  let a := if j = z then k else s.2 (j-z-1)
  ((a,p a),t)
def testAt (a b w j : ℕ) : Gate.Match := Gate.event j w a (a+1+(j-b))

def add (c : Canvas F) (p : Mem Bool) (k : ℕ) (s : Stack) (d₀ : Diary F) : Diary F :=
  let a := Gate.size d₀.1
  let b := Gate.tests d₀.1
  (Gate.tape (mass c) (a+(s.1+1))
    (write (Gate.target d₀.1) a (s.1+1) (atEnd p (tick c) a k s))
    (b+s.1) (write (Gate.trial d₀.1) b s.1 (testAt a b (mass c))),
    write d₀.2 b s.1 (fun _ => c))

abbrev Args (F : Type) := Canvas F × Mem Bool × ℕ × Stack × Diary F

theorem quick_add : Quick F (fun x : Args F => x.2.2.2.1.1+1)
    (fun x => add x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  refine Quick.pair (Quick.pair (Quick.fixed _ (by circuit))
    (Quick.pair (Quick.pair (Quick.fixed _ (by circuit)) ?_)
      (Quick.pair (Quick.fixed _ (by circuit)) ?_))) ?_
  · exact quick_write (by circuit) (by circuit) (by circuit)
      (show Fixed F (fun x : Args F × ℕ =>
        atEnd x.1.2.1 (tick x.1.1) (Gate.size x.1.2.2.2.2.1) x.1.2.2.1 x.1.2.2.2.1 x.2)
        by circuit)
  · exact Roll.gather (quick_write (by circuit) (by circuit) (by circuit)
      (show Fixed F (fun x : Args F × ℕ =>
        testAt (Gate.size x.1.2.2.2.2.1) (Gate.tests x.1.2.2.2.2.1) (mass x.1.1) x.2)
        by circuit)) (fun _ => Nat.le_succ _)
  · exact Roll.gather (quick_write (by circuit) (by circuit) (by circuit)
      (show Fixed F (fun x : Args F × ℕ => x.1.1) by circuit)) (fun _ => Nat.le_succ _)

end NR15.Root.Marks
