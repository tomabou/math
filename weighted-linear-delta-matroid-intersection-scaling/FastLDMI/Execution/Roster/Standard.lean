import FastLDMI.Execution.Roster.Classifier
import FastLDMI.Execution.Roster.Select

/-! # Every installed service satisfies the phase discipline -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Roster
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K : Type} {m i n x y N u : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "RequestT" => Cache.Rig.Request T I K
local notation "Found" => Cache.Rig.Exposed T I K
local notation "Reply" => Marked.Answer T I
local notation "PageT" => Tier.Tail.Progress T I K
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}
open Listing Numeric.Machine
variable {U F L R : Type}

open Audit.ListingErase
variable {g : Hardware} (v : g.Valid)

private theorem propagate {p' : Bank m i K} {b' : Book p'}
    (e : p = p') (k : HEq b b') (r : Standard b') : Standard b := by
  cases e
  cases eq_of_heq k
  exact r

universe w
private theorem heq_transport {a b : Type w} (e : a = b) (x : b) :
    HEq (Eq.mpr e x) x := by cases e; rfl

theorem standardInstall (P : Program) (h : Geometry m i N u d) (cfg : Margin.Settings) :
    Standard (Book.installed (K:=K) v P h cfg) := by
  refine propagate ?_ ?_ (standardMount v P h cfg (lowerSource v K N))
  · rw [Concrete.build,Nat.strongRecOn_eq]
    rfl
  · unfold Book.installed
    exact (heq_transport _ _).trans (heq_transport _ _)

theorem standardSelect (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Standard (Book.selected v K n x y) :=
  standardInstall (K:=K) v (g.program v)
    (Global.shape _ (prepareDims_chosen v.positive n x y)) (prepareDims g.degree n x y).out

theorem standard (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Standard (clockBook a K n x y) := by
  rw [clockBook_eq]
  exact standardSelect a.property K n x y

end
end FastLDMI.Roster
