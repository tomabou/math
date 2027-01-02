import NR15.Flag.ScriptAction

/-! Prepare the machine rows once, independent of external values. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Script
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}
    {G H : Mem F}
variable {X : Trial F} {A : Track F} {v : Static.Answers F}

def blank (F : Type) [Field F] : Query F :=
  ((((0,fun _ => (0,0,0,0)),fun _ => 0),Choice.all 0),((fun _ => 0),0),fun _ => 0)

def names (A : Track F) := tab (0,fun _ => 0) A.1 fun t => list (A.2 t)
def flags (A : Track F) := tab (fun _ => false) A.1 fun t => (A.2 t).1.2
def actions (A : Track F) := tab (blank F) A.1 fun t => cmds (A.2 t)
def records (A : Track F) : Mem (Static.Stage F) :=
  tab ((fun _ => (0,0)),fun _ _ => 0) A.1 fun t => ((A.2 t).2.1,fun _ _ => 0)
def book (X : Trial F) : Static.Book F :=
  (((X.1.1,flags X.1),names X.1),X.2.1,records X.1)
def ideal (X : Trial F) := Static.fill (book X) (exactAll X)
def plan (X : Trial F) : Static.Plan F := ((actions X.1,false),book X,X.2.2)
def run (X : Trial F) := Static.execute (plan X)

theorem act (e : t < A.1) : actions A t = cmds (A.2 t) := tab_in _ _ e

theorem alive : Static.live (book X) i t ↔ t < X.1.1 ∧ marked (X.1.2 t) i := by
  change t < X.1.1 ∧ flags X.1 t i = true ↔ _
  exact and_congr_right fun e => by rw [flags,tab_in _ _ e]; rfl

theorem active (e : t < X.1.1) : Static.live (ideal X) i t ↔ marked (X.1.2 t) i :=
  alive.trans (and_iff_right e)

theorem enumerated (e : t < X.1.1) : Static.listAt (book X) t = list (X.1.2 t) :=
  tab_in (0,fun _ => 0) (fun t => list (X.1.2 t)) e

theorem assigned (e : t < X.1.1) : Static.choice (book X) t i = entry (X.1.2 t) i := by
  change (records X.1 t).1 i = _
  rw [records,tab_in _ _ e]
  rfl

theorem step (e : t < X.1.1) :
    Static.step (ideal X) t i j = delta (X.1.2 t) i (exactAt X t j) := by
  change (Static.choice (book X) t i).2 * exactAll X t j (Static.choice (book X) t i).1 = _
  rw [assigned e]
  rfl

end NR15.Flag.Script
