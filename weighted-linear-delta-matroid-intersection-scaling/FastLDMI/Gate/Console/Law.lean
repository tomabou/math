import FastLDMI.Execution.Console.Series

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate.Control
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry Console
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000

variable {Γ A B K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}

/-- Local obligations for passing a predicate from batch calls to all issued words. -/
structure Law (b : Book p) (R : (I → ℤ) → Packet T I K → Prop)
    (W : Listing.Instruction b → Prop) : Prop where
  outer : ∀ x, W (.outer x)
  line : ∀ x, W (.line x)
  control : ∀ x, W (.control x)
  other : ∀ z arg, (∀ α, z ≠ .batch α) → W (.service z arg)
  batch : ∀ α x y l, R α x → (Console.Link.on (b:=b) (.batch α)).Fire x y l →
    ∀ w ∈ l, W w

variable {R : (Fin i → ℤ) → Global.Packet (Tips m i) (Fin i) K → Prop}
    {W : Listing.Instruction b → Prop}

def Holds (W : Listing.Instruction b → Prop) (q : ProgramList b) : Prop := ∀ w ∈ q, W w

theorem Holds.append {q r : ProgramList b} (a : Holds W q) (d : Holds W r) :
    Holds W (q ++ r) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (a w) (d w)

theorem Law.one (s : Law b R W) (x : Simple) : Holds W [.outer x] := by
  intro w hw
  rw [List.mem_singleton.mp hw]
  exact s.outer _

theorem Law.event (s : Law b R W) (e : Steps.Event) : Holds W [Console.event b e] :=
  s.one _

theorem Law.events (s : Law b R W) (l : List Steps.Event) :
    Holds W (l.map (Console.event b)) := by
  intro w hw
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
  exact s.outer _

theorem Law.read (s : Law b R W) {a : Input m i K Γ A} {x : Γ} {y : A}
    {q : ProgramList b} (e : a.Read b x y q) : Holds W q := by
  obtain ⟨l,_,rfl⟩ := e
  intro w hw
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
  exact s.line _

theorem read_value {a : Input m i K Γ A} {x : Γ} {y : A}
    {q : ProgramList b} (e : a.Read b x y q) :
    y = (a.program.eval p (a.arg.val x)).value := by
  obtain ⟨l,u,_⟩ := e
  exact ((Locals.Plan.exact _ _ _ _ _).mp u).1

theorem Law.fire (s : Law b R W) (z : Listing.Label i) (hz : ∀ α, z ≠ .batch α)
    {x y} {q : ProgramList b} (e : (Link.on (b:=b) z).Fire x y q) : Holds W q := by
  obtain ⟨t,_,rfl⟩ := e
  intro w hw
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
  cases j with
  | unit a => exact s.control a
  | feed a => exact s.other z a hz

end
end FastLDMI.Gate.Control
