import FastLDMI.Execution.Boundary.Table

/-! # Loading already evaluated values and executing elementary operations -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]

namespace Same

theorem slot (a : A) : Same (Script.slot (p:=p) a) (Pulse.ref a) :=
  ⟨rfl,rfl⟩

theorem build (a : A) : Same (Script.build (p:=p) a) (Pulse.ref a) :=
  ⟨rfl,rfl⟩

theorem present (a : A) : Same (Script.present (p:=p) a) (Pulse.ref (some a)) :=
  ⟨rfl,rfl⟩

theorem left (a : A × B) : Same (Script.left (p:=p) a) (Pulse.fst a) :=
  ⟨rfl,rfl⟩

theorem right (a : A × B) : Same (Script.right (p:=p) a) (Pulse.snd a) :=
  ⟨rfl,rfl⟩

theorem pair (a : A) (b : B) : Same (Script.pair (p:=p) a b) (Pulse.join a b) :=
  ⟨rfl,rfl⟩

theorem get (a : B → A) (j : B) : Same (Script.get (p:=p) a j) (Pulse.read a j) :=
  ⟨rfl,rfl⟩

theorem bit [DecidableEq B] (a : Finset B) (j : B) :
    Same (Script.bit (p:=p) a j) (Pulse.bit a j) :=
  ⟨rfl,rfl⟩

theorem add (x y : ℤ) : Same (Script.add (p:=p) x y) (Pulse.intAdd x y) :=
  ⟨rfl,rfl⟩

theorem sub (x y : ℤ) : Same (Script.sub (p:=p) x y) (Pulse.intSub x y) :=
  ⟨rfl,rfl⟩

theorem neg (x : ℤ) : Same (Script.neg (p:=p) x) (Pulse.intNeg x) :=
  ⟨rfl,rfl⟩

theorem half (x : ℤ) :
    Same (Script.half (p:=p) x) (Pulse.scalar .halve x) :=
  ⟨rfl,rfl⟩

end Same

end
end FastLDMI.Boundary
