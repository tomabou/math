import NR15.Root.CargoDraw

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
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

abbrev Add (F : Type) := (Canvas F × ℕ) × (Gate.Board × Display.Cards F) × Notes F
theorem quick_nextAt :
    Quick F (fun x : Add F => x.1.2)
      (fun x => nextAt x.1.1 x.1.2 x.2.1 x.2.2) :=
  Quick.pair (Quick.fixed _ (by circuit))
    (Quick.pair (Pile.quick_append.compose (show Fixed F (fun x : Add F =>
      (deck x.1.1,mass x.1.1,x.1.2,x.2.1.2)) by circuit))
      (Quick.fixed _ (by circuit)))

abbrev Press (F : Type) := (Desk F × Canvas F) × Wires.Flagged F
def attach (v : Desk F) (c : Canvas F) (wire : Wires.Flagged F) :=
  Carrier.append v.1.2 (Port.width v.1.1.1) v.1.1.2 (notes c)
    (v.1.2+mass c) wire.1

def firstSpan (x : Press F) : Carrier.Span F :=
  let v := x.1.1
  let c := x.1.2
  (((x.2.1,v.1.2+mass c),v.1.2,v.1.1.2),(notes c).2.1)

def secondSpan (x : Press F) : Carrier.Span F :=
  let v := x.1.1
  let c := x.1.2
  (((x.2.1,v.1.2+mass c),Port.width v.1.1.1,v.1.1.2),(notes c).2.2)

def pen (x : Press F) :=
  max (sweepFee x.2.1 x.1.1.1.2 x.1.1.1.1.2)
    (spreadFee x.2.1 (Port.width x.1.1.1.1.1))

theorem quick_attach : Quick F (pen (F:=F)) (fun x => attach x.1.1 x.1.2 x.2) := by
  refine Quick.pair (Quick.fixed _ (by circuit)) (Quick.pair ?_ ?_)
  · exact Roll.gather (quick_sweep.compose (show Fixed F (firstSpan (F:=F)) by circuit))
      (fun _ => le_max_left ..)
  exact Roll.gather (quick_spread.compose (show Fixed F (secondSpan (F:=F)) by circuit))
    (fun _ => le_max_right ..)

theorem pen_fee (u : Capped ε X r v χ S)
    (a : Carrier.Sized χ S wire.1 (TF.scale v.1.2)) (c : Canvas F) :
    pen ((v,c),wire)+1 ≤ bid v.1.2 X χ S := by
  have x := (a.sweep v.1.2 v.1.1.2).trans
    (u.rate (u.lot.trans ((Nat.le_succ _).trans u.cheap.1)) le_rfl)
  have y := (a.spread _).trans (u.rate u.cheap.2.1 (Nat.zero_le _))
  rw [pen, ←max_add_add_right] 
  exact max_le x y

end NR15.Root.Cargo
