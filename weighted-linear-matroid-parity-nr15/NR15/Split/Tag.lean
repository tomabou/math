import NR15.Split.Working
import NR15.Capture.Shaded
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}


open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {E clocks : Mem ℕ} {deck : Deck F}

/-- A certificate for the legs which are currently exposed, and for the
linear chart after applying the parent history. -/
def SeenAt (task : Reprice.Task (Ordinary.Name p S₀) n) (J : Selection p) (g : Part F n) :=
  ∀ l : Fin p, (Branched.layout task).leg (l,false) ∉ g.shape.hidden →
    (g.bits ((Branched.layout task).leg (l,false)) = true ↔ l ∈ J)

structure Tag (task : Reprice.Task (Ordinary.Name p S₀) n) (A : Mat F r p)
    (J : Selection p) (S : Selection r) (O : Parent F I n k (mates (Branched.layout task)))
    (D : I → Act F n) (g : Part F n) (m : Chart.Marks F) : Prop where
  face : SeenAt task J g
  saved : ∀ sub : S ⊆ S₀, Capture.Saved A J ((Branched.layout task).restrict sub)
    (reads g.medium (O.op D)) m

/-- Select a color in the first older level in whose cold part the leg
is exposed. This is used exclusively for proofs. -/
def moreBits (deck : Deck F) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d+1, i, j =>
    let a := (deck i).1.1 j
    let g := (deck i).2.1.1.1
    if g.cut a then moreBits deck d (i+1) a else g.board.2.1 a

def Masked (h : Pitch) (i : ℕ) (task : Reprice.Task (Ordinary.Name p S₀) n)
    (J : Selection p) (g : Part F n) (deck : Deck F) :=
  ∀ l : Fin p, (Branched.layout task).leg (l,false) ∈ g.shape.hidden →
    (moreBits deck (h.d+1-i) i ((Branched.layout task).leg (l,false)).val = true ↔ l ∈ J)

structure RunAt (h : Pitch) (i : ℕ) (clocks : Mem ℕ) (task : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r q)
    (O : Parent F I n k (mates (Branched.layout task))) (D : I → Act F n)
    (J : Selection p) (S : Selection r) (book : Binder F) (side : EntryData F)
    (j : ℕ) (g : Part F n) (deck : Deck F) (E : Mem ℕ) (m : Chart.Marks F) : Prop where
  work : Working h i clocks task A w L O D J S book side j g deck E
  tag : Tag task A J S O D g m
  inner : Masked h i task J g deck

def Crew (h : Pitch) (i : ℕ) (clocks : Mem ℕ) (task : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r q)
    (J : Selection p) (S : Selection r) (y : Bunch F) (m : Chart.Marks F) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (k : ℕ)
    (O : Parent F I n k (mates (Branched.layout task))) (D : I → Act F n)
    (book : Binder F) (side : EntryData F) (j : ℕ) (g : Part F n),
    y.1 = liveAt g book side ∧ RunAt h i clocks task A w L O D J S book side j g y.2.1 y.2.2 m

variable {m₁ : Chart.Marks F}

theorem RunAt.crew (x : RunAt h i clocks task A w L O D J S book side j g deck E m₁) :
    Crew h i clocks task A w L J S (bunch g book side deck E) m₁ :=
  ⟨I,inferInstance,inferInstance,k,O,D,book,side,j,g,rfl,x⟩


end NR15.Stairs
