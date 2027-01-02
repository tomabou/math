import NR15.Flag.MenuManifest
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


abbrev Tape (F : Type) := Mem (Sluice.Entry F) × Mem (Page F)
abbrev Cut (F : Type) := Tape F × ℕ × ℕ
abbrev Issue (F : Type) := (Cut F × Mix.Shelf) × ℕ × Bool × ℕ

def shift {X : Type} (d : Mem X) (o n : ℕ) := tab (d 0) n (fun j => d (o+j))
def sectionOf (d : Cut F) : Sluice.Run F :=
  (d.2.2,shift d.1.1 d.2.1 d.2.2)
def atPage (d : Cut F) : ℕ × Mem (Page F) :=
  (d.2.2,shift d.1.2 d.2.1 d.2.2)
def script (d : Issue F) (c : Bool) : Script F := (atPage d.1.1,d.2.2.1,c)
def deck (d : Issue F) : Mix.Deck F :=
  ((d.1.2,sectionOf d.1.1,d.2.1,d.2.2.1),d.2.2.2,
    recipe (script d false),recipe (script d true))

variable {d : Issue F} {a b : Mix.Shelf} {G : Grid F}
local notation "cut₀" => (Prod.fst (Prod.fst d))
local notation "start₀" => (Prod.fst (Prod.snd cut₀))
local notation "len₀" => (Prod.snd (Prod.snd cut₀))
local notation "table₀" => (Prod.fst cut₀)
local notation "public₀" => (Mix.call (((deck d,a),b),G) c)

theorem requested (d : Issue F) (c : Bool) :
    Requests d.1.1.1.2 d.1.1.2.1 (Mix.call (((deck d,a),b),G) c) (script d c) := by
  refine ⟨fun j h => tab_in _ (fun j => d.1.1.1.2 (d.1.1.2.1+j)) h,rfl,rfl,rfl,?_⟩
  cases c <;> rfl
theorem same (h : i < len₀) :
    (Sluice.path (public₀).1.1).2 i = d.1.1.1.1 (start₀+i) :=
  tab_in _ (fun j => d.1.1.1.1 (start₀+j)) h

end NR15.Flag.Aux.Station.Menu

