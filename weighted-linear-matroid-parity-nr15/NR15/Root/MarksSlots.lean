import NR15.Root.MarksExtends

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

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

variable (a : ArmLine h ρ Q x l ι χ m s paint)
include a
local notation "prior" => Gate.tests (Prod.fst d₀)
local notation "pad" => Gate.size (Prod.fst d₀)
local notation "nextD" => add c paint (ι x) s d₀

def forkPair (x y : I) (b : Bool) := if b then x else y

theorem slot (p : i < l.length) :
    Gate.target (nextD).1 ((pad)+1+i) = Display.tip ι χ l[i] (tick c) := by
  change write (Gate.target d₀.1) (pad) (s.1+1)
    (atEnd paint (tick c) (pad) (ι x) s) ((pad)+1+i) = _
  have q := a.names.1
  rw [write_in (by omega),atEnd,ite_eq_right (by omega : (pad)+1+i ≠ (pad)),
    show (pad)+1+i-(pad)-1=i by omega,a.names.2 _ p,
    a.color _ ((a.arms.all _).mp (List.getElem_mem p)).1]
  rfl

theorem base :
    Gate.target (nextD).1 (pad) = Display.tip ι χ x (tick c) := by
  change write (Gate.target d₀.1) (pad) (s.1+1)
    (atEnd paint (tick c) (pad) (ι x) s) (pad) = _
  rw [write_in (by omega),atEnd,ite_eq_left rfl,a.color _ a.arms.star.mem]
  rfl

theorem enter (p : i < l.length) :
    Dock ι χ (forkPair x l[i]) (nextD) c ((prior)+i) := by
  have q := a.names.1
  have g : (prior) ≤ (prior)+i ∧ (prior)+i < (prior)+s.1 := by omega
  have r : Gate.trial (nextD).1 ((prior)+i) =
      Gate.event ((prior)+i) (mass c) (pad) ((pad)+1+i) := by
    change write (Gate.trial d₀.1) (prior) s.1 (testAt (pad) (prior) (mass c)) ((prior)+i) = _
    rw [write_in g,testAt,Nat.add_sub_cancel_left]
  refine ⟨g.2,write_in (ar:=d₀.2) (f₀:=fun _ => c) g,?_,?_,?_,?_,?_⟩ <;> rw [r]
  · rfl
  · change (pad) < (pad)+(s.1+1)
    omega
  · change (pad)+1+i < (pad)+(s.1+1)
    omega
  · exact base a
  · exact slot a p

theorem every (p : (prior) ≤ j) (q : j < Gate.tests (nextD).1) :
    ∃ i, ∃ r : i < l.length, j = (prior)+i ∧
      Dock ι χ (forkPair x l[i]) (nextD) c j := by
  change j < (prior)+s.1 at q
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le p
  have y : i < l.length := by rw [←a.names.1];omega
  exact ⟨i,y,rfl,enter a y⟩

end NR15.Root.Marks
