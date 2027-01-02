import NR15.Flag.PaleFromBottom
import NR15.Flag.PalePresent
import NR15.Flag.PaleBatchCost
import NR15.Flag.PaleBatchResult

/-! Request three black-channel probes for every satellite and
write the raw blank responses explicitly. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)

namespace Pale
variable {a : Fold.Slot x} {b₀ : Level.Sound N x} {I : Ids}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)
  [Fintype U]
  {e : ↥(TF.Children z k) → Ledger F N (Fin m)}
  {d₀ : Ledger F N (Fin m)}


variable {V : Batch.Input F} {src : ℕ → Fin m} {n : ℕ}
  (little : ∀ l : ↥(TF.Children z k), l ≠ b →
      Dyad M x s (g+1) (z.hubs.hub l.val) (e l))

namespace Slip
open Fold

abbrev Ticket (F : Type) := Fold.Panel F × ℕ × Ids
abbrev ArrayIn (F : Type) :=
  Ticket F × Counter.Handle × Grid F × ℕ × TagTree.Array

def total (t : Ticket F) := 3*t.2.2.1
def shelf (t : Ticket F) := Fold.Panel.lists t.1 t.2.1
def head (t : Ticket F) := headAt (Fold.Panel.directory t.1).1 t.2.1
def firstDepth (t : Ticket F) := firstAt (Fold.Panel.directory t.1).1 t.2.1
def lastDepth (t : Ticket F) := lastAt (Fold.Panel.directory t.1).1 t.2.1
def left (t : Ticket F) (i : ℕ) := t.2.2.2 i
def right (t : Ticket F) (i : ℕ) := Fold.Panel.peer t.1 (left t i)
def token (t : Ticket F) (i : ℕ) := Fold.Panel.serial t.1 (left t i)
def step (t : Ticket F) (i : ℕ) := Fold.exitAt (shelf t) (left t i)
def trialRow (t : Ticket F) (i : ℕ) := Probe.trialAt t.1.1 (step t i-1) (head t)
def query (t : Ticket F) (j i : ℕ) :=
  let r := j/3
  if j%3 = 0 then trialRow t r i
  else Probe.pairAt t.1.1 (step t r-1) i (if j%3 = 1 then left t r else right t r)
def response (a : ArrayIn F) (j : ℕ) :=
  store (a.2.2.1 j) a.2.1.2 (query a.1 j (head a.1))
def wage (t : Ticket F) := Slice.wage t.1.1.1
def prices (t : Ticket F) (i : ℕ) :=
  (wage t (step t i) (head t),wage t (step t i) (left t i),wage t (step t i) (right t i))

def item (a : ArrayIn F) (i : ℕ) : Batch.PairData F :=
  let t := a.1
  ((response a (3*i),(trialRow t i (left t i),response a (3*i+1)),
    trialRow t i (right t i),response a (3*i+2)),(left t i,right t i,token t i),prices t i)

def blank (F : Type) [Field F] : Batch.PairData F :=
  ((fun _ => 0,(0,fun _ => 0),0,fun _ => 0),(0,0,0),0,0,0)

def plan (a : ArrayIn F) : Batch.Input F :=
  let t := a.1
  ((a.2.1,t.2.2.1,tab (blank F) t.2.2.1 (item a)),
   (wage t (lastDepth t) (head t),wage t (firstDepth t) (head t)),a.2.2.2)

def Pays (a : ArrayIn F) (d : Ledger F N (Fin m)) :=
  ∀ j < total a.1,
    Bundle.Shows d a.2.1.1 (Probe.row N (query a.1 j)) true (a.2.2.1 j)

end Slip
end Pale
end NR15.Flag.Ordered

