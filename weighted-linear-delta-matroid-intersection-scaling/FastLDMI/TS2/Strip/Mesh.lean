import FastLDMI.TS2.Strip.Tiny
import FastLDMI.Arms.DNS.Main

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Dag Coordinates
variable [Fintype I] [DecidableEq I] [DecidableEq K]

/-- Fixed index arrays and loop bounds.  Only the height and the chunk
length are policy choices.  The numeric dimensions are array lengths. -/
structure Rig (I V : Type) where
  n : ℕ
  k : ℕ
  u : Axis V
  d : Axis I
  α : V ≃ Fin n
  δ : I ≃ Fin k
  T : ℕ
  l : ℕ
  β : MM.Bank

namespace Rig

variable (p : Rig I V)

def finish (B : Matrix V V K) (L : Work I V K) :=
  blocks p.β p.d p.u p.α p.δ p.T B p.n L

def bill (K : Type) [Field K] :=
  budget p.β K p.k p.n p.T

def unit (K : Type) [Field K] :=
  p.bill K + p.T*(200+48*p.k+7*DNS.rate p.l*p.n)

structure Good : Prop where
  pos : 0 < p.T
  cover : p.n ≤ p.T*p.T
  size : p.n ≤ 2^p.l
  engine : p.β.Good

end Rig

/-- Test the first three tags of the stored sparse list, retain the two
addresses in a terminal call, dispatch and read the returned references. -/
def inspect := steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.jump,.read,.read,
    .read,.jump,.read,.read,.jump,.read,.read,.read]

/-- Visit a node of the list of zones, make the two calls and write the
returned bank and zone reference together into one cons cell. -/
def step := steps [.read,.jump,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.write,
    .write,.write,.write,.write]

mutual

inductive Mesh (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V) :
    Finset V → Bank I V K → ℕ → Prop
  | empty : Mesh p h B U ∅ (nilbank p.d V K).val (inspect+(nilbank p.d V K).time)
  | pair {s i j} : s.card = 2 → order p.u s = [i,j] →
      Mesh p h B U s (leaf K p.d i j U).val (inspect+(leaf K p.d i j U).time)
  | branch {s P L m t} : 2 < s.card → DNS.Fresh p.u h B p.l s P m →
      Stem p h B U P L t →
      Mesh p h B U s (p.finish B L).val (inspect+m+t+(p.finish B L).time)

inductive Stem (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V) :
    List (Site V K) → Work I V K → ℕ → Prop
  | nil : Stem p h B U [] [] (steps [.read,.jump,.write])
  | cons {X A P L u v} : Mesh p h B U X.zone A u → Stem p h B U P L v →
      Stem p h B U (X::P) ((X,A)::L) (step+u+v)

end

end Strip

end
end FastLDMI.TS2
