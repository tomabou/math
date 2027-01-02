import NR15.Exception.Profile
import NR15.Exception.GuessPay
import NR15.Tier.SbDrive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ


def group (κ : Replace.Packet F) (w : Mem ℕ) (k : ℕ) := w (point κ k)
def axisId (a : ℕ) (w : Mem ℕ) (v : ℕ) :=
  build (tab false a fun j => decide (w j = v)) a
def marksId (n : ℕ) (w : Mem ℕ) (m : Mem Bool) (v : ℕ) :=
  build (tab false n fun j => decide (w j = v) && m j) n
def eligible (a : ℕ) (κ : Replace.Packet F) (w : Mem ℕ) (v : ℕ) (k : ℕ) :=
  decide (group κ w k = v) && decide (point κ k < a)
def timesId (a : ℕ) (κ : Replace.Packet F) (w : Mem ℕ) (v : ℕ) :=
  build (tab false κ.1 (eligible a κ w v)) κ.1

def entry (κ : Replace.Packet F) (k i : ℕ) := -Spur.raw κ k i
def pivots (κ : Replace.Packet F) (R D : Directory) :=
  tab 0 (count D) fun k => whereIs R (point κ (row D k))
def coeff (κ : Replace.Packet F) (R D : Directory) :=
  rectangle (count D) (count R) fun k i => entry κ (row D k) (row R i)
def block (R : Directory) (l : ℕ) (X : Grid F) :=
  rectangle (count R) l fun i j => X (row R i) j
def scatter (R : Directory) (X Y : Grid F) :=
  NR15.Scatter.place R X (fun i => Y (whereIs R i))
def rewriteRows (b _k l : ℕ) (κ : Replace.Packet F) (R D : Directory) (X : Grid F) :=
  scatter R X (Kernel.adaptive b (count R) l (count D)
    (pivots κ R D) (coeff κ R D) (block R l X))
def sectionAt (n b a l : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) (v : ℕ) (X : Grid F) :=
  rewriteRows b (count (marksId n w m v)) l κ (axisId a w v) (timesId a κ w v) X

def live (κ : Replace.Packet F) (w : Mem ℕ) (t : ℕ) :=
  build (tab false t (fun k => decide (group κ w k = group κ w t))) t
def first (κ : Replace.Packet F) (w : Mem ℕ) (t : ℕ) :=
  decide (count (live κ w t) = 0)

def stage (n b a l : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) (t : ℕ) (X : Grid F) :=
  if first κ w t then sectionAt n b a l κ m w (group κ w t) X else X
def stream (n b a l : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) (X : Grid F) :=
  scan X (stage n b a l κ m w)
def execute (n b a l : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) (X : Grid F) :=
  stream n b a l κ m w X κ.1

def Mode (n d a l : ℕ) : Prop := (a = d ∧ l = n) ∨ (a = n ∧ l = d)
def Has (κ : Replace.Packet F) (w : Mem ℕ) (t v : ℕ) : Prop :=
  ∃ k < t, group κ w k = v

def global (κ : Replace.Packet F) (X : Grid F) := Kernel.state (point κ) (entry κ) X


end NR15.Exception.Crew
