import NR53.ReserveReportCost
import NR53.ReserveRankProgram
import NR53.ViewAdapter

/-! Drop the matrix handle from the mutable state. Restoring it is a proof operation local to one read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Panel
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
open Scope
variable {U : Type} {s₀ : Plate F} {r₀' : ℕ} {p : Pane F} {z : Office F} {q : Index}
  {ℓ : I → ℕ} {V : I → Plate F} {A₀ : I → Pane F}

def putGrid (x : Data F) (g : Grid F) : Data F := (x.1,x.2.1,g,x.2.2.2)
def dropGrid (x : Data F) : Data F := putGrid x (fun _ _ => 0)
def loadPane (p : Pane F) (g : Grid F) : Pane F := (putGrid p.1 g,p.2)
def cutPane (p : Pane F) : Pane F := (dropGrid p.1,p.2)
def cutOffice (z : Office F) : Office F := ((cutPane z.1.1,z.1.2),z.2)

def Reflects (V : Plate F) (s : ℕ) (p : Pane F) := p.1.2.2.1 = shine s V

theorem Reflects.restore (v : Reflects s₀ r₀' p) :
    loadPane (cutPane p) (shine r₀' s₀) = p := by
  rw [← v]
  rfl

theorem fixed_loadPane {g : X → Grid F} (p : Fixed F p₁) (q : Fixed F g) :
    Fixed F (fun i => loadPane (p₁ i) (g i)) :=
  (p.fst.fst.pair (p.fst.snd.fst.pair (q.pair p.fst.snd.snd.snd))).pair p.snd

end NR53.Reserve.Panel
