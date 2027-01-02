import NR15.Flag.JournalExecute

/-! The interface for a physical stage involves just a single
probing row, its small circuit, and its live target names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {X : Type}
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.RangeCheck Numerical
variable {Q : Query F} {J : Ids}

def changedRow (Q : Query F) (m : Mem F) (e : Bool) :=
  if e then m else Query.run Q m
def applies (x : Book F) (Q : Query F) (t i : ℕ) (m : Mem F) :=
  Lane.delta (record x t).1 (exponent x) 0 (key x t i)
    (Wires.evaluate (Query.plan Q).1 m) (m (Query.origin Q))
def stageOK (x : Book F) (Q : Query F) (e : Bool) (q : ℕ) (G H : Grid F) :=
  ∀ l < (probes x).1, ∀ m : Mem F,
    let j := (probes x).2 l
    let t := visit (depth x) e q
    (∀ i, ¬ live x i t → m i = G j i) →
    (∀ i, live x i t → applies x Q t i m = step x t i j) ∧
    (∀ i, changedRow Q m e i = if live x i t then m i else H j i)

variable {H : ℕ → Grid F} {a : Plan F}

theorem drives (h : ∃ v, a.2.1 = fill x v) (b : a.2.2 = H 0)
    (f : ∀ q < depth x, Follows x a.1.2 q (H q) (H (q+1)))
    (w : ∀ q < depth x, stageOK x (a.1.1 (visit (depth x) a.1.2 q)) a.1.2 q
      (H q) (H (q+1))) :
    Drives answer a x H := by
  refine ⟨h,b,f,?_⟩
  intro q d v G _ p
  let Q := a.1.1 (visit (depth x) a.1.2 q)
  change linked x _ (values (Q,probes x,G),pivots (Q,probes x,G)) ∧
    Writes x a.1.2 q _ G (respond (Q,probes x,G) a.1.2).2
  constructor
  · intro i g j u
    dsimp only
    rw [at_row u,at_pivot u]
    exact (w q d j u (G ((probes x).2 j)) (p _ u)).1 _ g
  intro j u i
  dsimp only
  rw [at_reply u]
  exact (w q d j u (G ((probes x).2 j)) (p _ u)).2 i

end NR15.Flag.Journal
