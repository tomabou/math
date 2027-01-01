import FastLDMI.Execution.Console.Represents

/-! # Service and integer command leaves -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Console
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000
set_option linter.unusedSectionVars false

variable {Γ Δ Θ A B C K : Type} {m i n x y : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}

open Wires (Aligned)
variable {s : Pulse A} {x : Γ} {a : Input m i K Γ A}

theorem service {g : Gate m i K Γ A B} (h : Prepared p a x s) :
    Represents b (.invoke (resolve b g x).op s) (.service g a) x := by
  constructor
  · intro y w d
    obtain ⟨j,rfl,rfl⟩ := d
    obtain ⟨l,u,f⟩ := Prepared.obtain_read h b
    obtain ⟨r,v,i⟩ := Link.forward j
    refine ⟨_,⟨_,l,r,u,v,rfl⟩,?_⟩
    exact cat (cat (cat f (mark b _)) (interval i)) (mark b _)
  · intro y q d
    obtain ⟨u,l,r,dv,w,rfl⟩ := d
    obtain rfl := (Prepared.read_value h dv).symm
    obtain ⟨j,rfl,i⟩ := Link.backward w
    refine ⟨_,⟨j,rfl,rfl⟩,?_⟩
    exact cat (cat (cat (line h dv) (mark b _)) (interval i)) (mark b _)

theorem arithmetic {c : Arithmetic m i A B} {f : A → B} {r : Numeric.Machine.Prog f}
    (h : Prepared p a x s) (e : c.machine p = Audit.ScalarMachine.compile r) :
    Represents b (.number r s) (.arithmetic c a) x := by
  constructor
  · intro y w d
    obtain ⟨rfl,rfl⟩ := d
    obtain ⟨l,u,g⟩ := Prepared.obtain_read h b
    have j : Audit.ScalarMachine.runs (c.machine p) s.val (Steps.runProg r s.val) := by
      rw [e,Audit.ScalarMachine.prog_iff]
    exact ⟨_,⟨_,l,_,u,j,rfl,rfl⟩,cat (cat g (mark b _)) (marks b _)⟩
  · intro y q d
    obtain ⟨u,l,v,dv,w,rfl,rfl⟩ := d
    obtain rfl := (Prepared.read_value h dv).symm
    rw [e,Audit.ScalarMachine.prog_iff] at w
    subst v
    exact ⟨_,⟨rfl,rfl⟩,cat (cat (line h dv) (mark b _)) (marks b _)⟩

end
end FastLDMI.Console
