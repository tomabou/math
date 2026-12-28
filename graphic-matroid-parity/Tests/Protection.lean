import GMP.Execution.Protect
import Mathlib.Algebra.Field.ZMod

/-!
# Examples of explicit guards and their complete traces

An invalid ordinary read or write is replaced by a length read, an
assignment, a comparison and a branch. No array element is accessed
in the default arm. On a hit one scalar access follows the branch.
-/

namespace GMP.Execution.Protection

abbrev K := ZMod 2
abbrev State := Array ℕ × ℕ

def loadAt : Code K State ℕ :=
  .observe (.read .index (.fst .arg) (.snd .arg) (.lit .index 7))

def replaceAt : Code K State (Array ℕ) :=
  .store .index .fst (.snd .arg) (.lit .index 13)

def test : List Event := [.load,.assign,.compare,.guard]

#guard loadAt.protect.eval (#[],0) == (7,test)
#guard loadAt.protect.eval (#[2,3],1) == (3,test ++ [.load])
#guard loadAt.protect.eval (#[2,3],2) == (7,test)
#guard replaceAt.protect.eval (#[9],0) == (#[13],test ++ [.store])
#guard replaceAt.protect.eval (#[9],1) == (#[9],test)

def remAt : Code K (ℕ × ℕ) ℕ :=
  .observe (.idx .mod (.fst .arg) (.snd .arg))

def divAt : Code K (ℕ × ℕ) ℕ :=
  .observe (.idx .div (.fst .arg) (.snd .arg))

def quotient : Code K (K × K) K :=
  .observe (.field .div (.fst .arg) (.snd .arg))

#guard remAt.protect.eval (17,0) == (17,[.compare,.guard])
#guard remAt.protect.eval (17,5) == (2,[.compare,.guard,.arithmetic])
#guard divAt.protect.eval (17,0) == (0,[.compare,.guard])
#guard divAt.protect.eval (17,5) == (3,[.compare,.guard,.arithmetic])
#guard quotient.protect.eval (1,0) == (0,[.zeroTest,.guard,.field])
#guard quotient.protect.eval (1,1) == (1,[.zeroTest,.guard,.field])

def step : Code K (ℕ × State) State :=
  .output (.update .index (.comp .snd .swap) (.fst .arg) (.fst .arg)) .swap

def scan : Code K State State := .loop (.snd .arg) step

def first : Code K State State :=
  .untilFlag (.snd .arg) (.output step (.save .bit (.lit .bit true)))

#guard erase (scan.eval (#[3,4],3)) == ((#[0,1],3),10)
#guard erase (scan.protect.eval (#[3,4],3)) == ((#[0,1],3),21)
#guard first.protect.eval (#[3,4],3) == ((#[0,4],3),.guard :: test ++ [.store,.guard])
#guard first.protect.eval (#[],3) == ((#[],3),.guard :: test ++ [.guard])

theorem total (s : State) : scan.protect.Defined s ∧ first.protect.Defined s :=
  ⟨(scan.protect_spec s).1,(first.protect_spec s).1⟩

#print axioms ScalarTerm.protect_spec
#print axioms Code.protect_spec

end GMP.Execution.Protection

