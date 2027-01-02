import NR15.Flag.StaticCorrect
import NR15.Flag.SmallExtra

/-! A stage has two compatible meanings. On ordinary slots it
adds one scalar multiple of a local wire. Elsewhere it merely
runs the residual program. Both meanings ignore all the old
ordinary values when evaluating the local wires. -/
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


abbrev Act (F : Type) := (Ids × Mem Bool) × Mem (Loom.Op F) × Query F
def list (x : Act F) := x.1.1
def marked (x : Act F) (i : ℕ) := x.1.2 i = true
def entry (x : Act F) (i : ℕ) := x.2.1 i
def cmds (x : Act F) := x.2.2
def wire (x : Act F) (m : Mem F) := Wires.evaluate (Query.plan (cmds x)).1 m
def delta (x : Act F) (i : ℕ) (m : Mem F) := (entry x i).2 * wire x m (entry x i).1
def change (x : Act F) (G : Mem F) := fun i =>
  if marked x i then G i + delta x i G else Query.run (cmds x) G i

def Maps (x : Act F) (G H : Mem F) :=
  ∀ m : Mem F, (∀ i, ¬ marked x i → m i = G i) →
    (∀ i, marked x i → G i + delta x i m = H i) ∧
    (∀ i, Query.run (cmds x) m i = if marked x i then m i else H i)

variable {x : Act F}

theorem Maps.real (u : Maps x G H) : change x G = H := by
  obtain ⟨d,y⟩ := u G (fun _ _ => rfl)
  ext i
  rw [change,y]
  split
  next h => exact d _ h
  rfl

theorem Maps.agree (u : Maps x G H) (m₀ : Mem F)
    (e : ∀ i, ¬ marked x i → m₀ i = G i) (h : marked x i) :
    delta x i m₀ = delta x i G :=
  add_left_cancel (((u m₀ e).1 i h).trans ((u G (fun _ _ => rfl)).1 i h).symm)

abbrev Track (F : Type) := ℕ × Mem (Act F)
abbrev Trial (F : Type) := Track F × Ids × Grid F
def history (a : Track F) (m : Mem F) :=
  scan m (fun i g => change (a.2 i) g)
def exactAt (a : Trial F) (t : ℕ) (j : ℕ) := history a.1 (a.2.2 j) t
def exactAll (a : Trial F) (t : ℕ) (j : ℕ) := wire (a.1.2 t) (exactAt a t j)
def Blends (a : Trial F) :=
  ∀ t < a.1.1, ∀ j < a.2.1.1, Maps (a.1.2 t) (exactAt a t (a.2.1.2 j))
    (exactAt a (t+1) (a.2.1.2 j))

end NR15.Flag.Script
