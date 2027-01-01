import FastLDMI.Execution.Roster.Mounted

/-! # Resolving recursive calls at strictly smaller sizes -/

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

variable {g : Hardware} (v : g.Valid)

def lowerSource (K : Type) [Field K] [DecidableEq K] (N : ℕ) :
    Finder.Tied.Source K :=
  Concrete.source (N:=N) v (fun j _ => Concrete.build v K j)

theorem transport {p' : Bank m i K} {b' : Book p'} {f : Action m i K}
    (e : p = p') (k : HEq b b') (r : Matches b' f) : Matches b f := by
  cases e
  cases eq_of_heq k
  exact r

universe w
private theorem mpr_heq {a b : Type w} (e : a = b) (x : b) :
    HEq (Eq.mpr e x) x := by cases e; rfl

theorem installed (P : Program) (h : Geometry m i N u d) (cfg : Margin.Settings) :
    Matches (Book.installed (K:=K) v P h cfg) (table v P h cfg (lowerSource v K N)) := by
  refine transport ?_ ?_ (mounted v P h cfg (lowerSource v K N))
  · rw [Concrete.build,Nat.strongRecOn_eq]
    rfl
  · unfold Book.installed
    exact (mpr_heq _ _).trans (mpr_heq _ _)

end
end FastLDMI.Roster
