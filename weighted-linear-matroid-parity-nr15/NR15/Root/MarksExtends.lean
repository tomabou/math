import NR15.Root.Marks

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

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

structure Past (d₀ d₁ : Diary F) : Prop where
  size : Gate.size d₀.1 ≤ Gate.size d₁.1
  tests : Gate.tests d₀.1 ≤ Gate.tests d₁.1
  names : ∀ i < Gate.size d₀.1, Gate.target d₁.1 i = Gate.target d₀.1 i
  tape : ∀ i < Gate.tests d₀.1, Gate.trial d₁.1 i = Gate.trial d₀.1 i ∧ d₁.2 i = d₀.2 i

theorem Past.refl (d₀ : Diary F) : Past d₀ d₀ :=
  ⟨le_rfl,le_rfl,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl⟩⟩
theorem Past.trans (u : Past d₀ d₁) (v : Past d₁ d₂) : Past d₀ d₂ :=
  ⟨u.size.trans v.size,u.tests.trans v.tests,
    fun i p => (v.names i (p.trans_le u.size)).trans (u.names i p),
    fun i p => ⟨(v.tape i (p.trans_le u.tests)).1.trans (u.tape i p).1,
      (v.tape i (p.trans_le u.tests)).2.trans (u.tape i p).2⟩⟩
theorem past : Past d₀ (add c paint k s d₀) :=
  ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,fun _ h => write_before h,
    fun _ h => ⟨write_before h,write_before (ar:=d₀.2) (n:=s.1) (f₀:=fun _ => c) h⟩⟩

structure Dock (ι : I → ℕ) (χ : I → Bool) (ends : Bool → I) (d₀ : Diary F)
    (c : Canvas F) (i : ℕ) : Prop where
  valid : i < Gate.tests d₀.1
  note : d₀.2 i = c
  tag : (Gate.trial d₀.1 i).1 = (i,mass c)
  left : (Gate.trial d₀.1 i).2.1 < Gate.size d₀.1
  right : (Gate.trial d₀.1 i).2.2 < Gate.size d₀.1
  head : Gate.target d₀.1 (Gate.trial d₀.1 i).2.1 = Display.tip ι χ (ends true) (tick c)
  tail : Gate.target d₀.1 (Gate.trial d₀.1 i).2.2 = Display.tip ι χ (ends false) (tick c)

theorem Dock.transfer (v : Dock ι χ ends d₀ c i) (u : Past d₀ d₁) :
    Dock ι χ ends d₁ c i := by
  obtain ⟨a,b⟩ := u.tape i v.valid
  refine ⟨v.valid.trans_le u.tests,b.trans v.note,by rw [a,v.tag],
    by rw [a];exact v.left.trans_le u.size,by rw [a];exact v.right.trans_le u.size,
    by rw [a,u.names _ v.left,v.head],by rw [a,u.names _ v.right,v.tail]⟩

theorem Dock.result (v : Dock ι χ ends d₀ c i) :
    Gate.progress d₀.1 (i+1) = (mass c,i+1) := by
  simp [Gate.progress,v.tag]

end NR15.Root.Marks
