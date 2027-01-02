import NR15.Flag.DeckSound
import NR15.Flag.DeckPaid

/-! Compile the common input directory and supplied probe memory
into an actual solver request. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Deck
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {L : Type} [DecidableEq L] {N n j : ℕ}
    {ι : Type} {T : ι → ℝ}


abbrev Dock (F : Type) :=
  (Input × ℕ) × (PairGrid.Readings F × Mem F) × (ℕ × ℕ) × TagTree.Array
def source (u : Dock F) := u.1.1
def chosen (u : Dock F) := row (source u) u.1.2
def rows (u : Dock F) := u.2.1.1
def trial (u : Dock F) := u.2.1.2
def limit (u : Dock F) := u.2.2.1.1
def height (u : Dock F) := u.2.2.1.2
def old (u : Dock F) := u.2.2.2

def prepare (u : Dock F) (v : Storage) : Relay.Input F :=
  ((((desk v (chosen u).1.1,rows u),trial u),v.2.1),u.2.2.1,(chosen u).2,v.2.2,old u)
def deliver (u : Dock F) := prepare u (build (source u))

theorem paid_deliver {a : ι → Dock F} (t : Budget T)
    (u : ∀ i, (length (source (a i)):ℝ) ≤ T i) :
    Paid F a (deliver ∘ a) T := by
  have p := (Fixed.var (X:=Dock F) (F:=F)).fst.fst.paid a t
  exact (Paid.input.pair (p.seq (paid t u))).thenFixed
    (show Fixed F (fun x : Dock F × Storage => prepare x.1 x.2) by circuit) t

def Solve (J : Relay.Solver F) (x : Dock F) (y : Bundle.Block F) (t : ℝ) :=
  1 ≤ t ∧ (length (source x):ℝ) ≤ t ∧ Relay.Runs J (deliver x) y t

theorem bill (J : Relay.Solver F) : Bill F (Solve J) := by
  apply Bill.uniform
  intro I a b T h
  exact (paid_deliver (fun i => (h i).1) (fun i => (h i).2.1)).seq
    ((Relay.paid J).paid fun i => (h i).2.2)

end NR15.Flag.Ordered.Deck

