import TinyBounds

/-! # Activation and displacement bounds

A successful step keeps the active terminals and makes a new one live.
The number of dormant blocks bounds the remaining shifts. At each of the
two activation levels, the current network is reconstructed from the
original coefficients and the accumulated displacement.
-/

set_option autoImplicit false
noncomputable section
open Fintype
namespace SymbolicRank
namespace Activation

variable {I F : Type} [Field F] [DecidableEq I] [Fintype I]

def Pass (p : Net I F) (o : Bool) (j : I) (w : I → F) :=
  p.OK w ∧ p.Retain (p.move w) ∧ (p.move w).Live o j

/-- Guarantees needed by the iteration at a fixed centre. -/
structure Progress (p : Net I F) (o : Bool) (S : I → Prop) (w : I → F) : Prop where
  on : On S w
  regular : p.OK w
  vanishes : p.h w = 0
  ready : (p.move w).Ready o S
  drops : ((p.move w).dormant o S).card < (p.dormant o S).card

theorem progress {p : Net I F} {o : Bool} {S : I → Prop} {j : I} {w : I → F}
    (ready : p.Ready o S) (zero : ¬ p.N (p.liveSet o S)) (sj : S j)
    (absent : ¬ p.Live o j) (on : On (p.liveSet o S) w) (found : Pass p o j w) :
    Progress p o S w := by
  obtain ⟨ok,keep,add⟩ := found
  refine ⟨on.mono (fun _ i => i.1),ok,p.vanishes zero on ok,
    fun h i hi => keep.1 _ (ready h i hi),?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_def]
  constructor
  · intro i hi
    obtain ⟨si,n⟩ := Net.dormant_mem.mp hi
    exact Net.dormant_mem.mpr ⟨si,fun l => n (keep.live i l)⟩
  · exact fun sub => (Net.dormant_mem.mp (sub (Net.dormant_mem.mpr ⟨sj,absent⟩))).2 add

def Rejected (p : Net I F) (o : Bool) (S : I → Prop) (i : I × Bool) :=
  S i.1 → ¬ p.Live o i.1 →
    ¬ ∀ c : F, c ≠ 0 → (p.probe o i.1 i.2 c).N (p.liveSet o S)

structure Centre (p : Net I F) (o : Bool) (S : I → Prop) (z : I → F) (fuel : ℕ) : Prop where
  on : On S z
  regular : p.OK z
  vanishes : p.h z = 0
  ready : (p.move z).Ready o S
  remaining : ((p.move z).dormant o S).card ≤ fuel

namespace Centre
variable {p : Net I F} {o : Bool} {S : I → Prop} {z w : I → F} {r : ℕ}

theorem initial {N : ℕ} (hn : card I ≤ N) (ready : p.Ready o S) :
    Centre p o S 0 N := by
  refine ⟨On.zero _,p.OK_zero,p.h_zero,by rwa [Net.move_zero],?_⟩
  exact (Finset.card_le_univ _).trans hn

theorem next (h : Centre p o S z r) (a : Progress (p.move z) o S w) :
    0 < r ∧ Centre p o S (z+w) (r-1) := by
  have lt := a.drops.trans_le h.remaining
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) lt, h.on.add a.on,
    (Net.OK_move h.regular _).mp a.regular,?_,?_,?_⟩
  · rw [Net.h_move h.regular a.regular,h.vanishes,a.vanishes,zero_add]
  · rw [Net.move_move h.regular a.regular]
    exact a.ready
  · rw [Net.move_move h.regular a.regular]
    omega

theorem hit (h : Centre p o S z r) (on : On S w) (ok : (p.move z).ScalarTest w) :
    On S (z+w) ∧ p.ScalarTest (z+w) := by
  refine ⟨h.on.add on,(Net.OK_move h.regular _).mp ok.1,?_⟩
  rw [Net.h_move h.regular ok.1,h.vanishes,zero_add]
  exact ok.2

theorem miss (h : Centre p o S z r) (no : ¬ (p.move z).N S) : ¬ p.N S := by
  rintro ⟨x,on,ok,nz⟩
  have e : z + (x-z) = x := by abel
  have k := (Net.OK_move h.regular (x-z)).mpr (by rwa [e])
  apply no
  refine ⟨_,on.sub h.on,k,?_⟩
  have val := Net.h_move h.regular k
  rw [e,h.vanishes,zero_add] at val
  rwa [← val]
end Centre

/-- Height of the trial network obtained by perturbing a terminal. -/
def probeHt (b L : ℕ) := b + (L + b + 1) + 1

def width (L Y : ℕ) := L+Y+1
def lineHt (N b L Y : ℕ) := width L Y + moveHeight N (b + width L Y)
def testHt (N b L Y H : ℕ) := probeHt b L + H + lineHt N b L Y

def used (k L Y : ℕ) := 1 + k * (width L Y + 1)
def output (N L Y : ℕ) := used (N+1) L Y
def base (N B L Y : ℕ) := B + output N L Y
def translated (N B L Y : ℕ) := moveHeight N (base N B L Y)
def request (N B L Y : ℕ) := probeHt (translated N B L Y) L
def peak (N B L Y H : ℕ) :=
  translated N B L Y + testHt N (translated N B L Y) L Y H + output N L Y

theorem used_step (k L Y : ℕ) :
    used k L Y + width L Y + 1 = used (k+1) L Y := by
  unfold used
  ring

theorem used_le {k N : ℕ} (h : k ≤ N+1) (L Y : ℕ) : used k L Y ≤ output N L Y :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def intermediate (N L : ℕ) := output N L (tinyOut N L)

def midHeight (N B L : ℕ) :=
  peak N B L (tinyOut N L) (hTiny N (request N B L (tinyOut N L)) L)

end Activation

open Activation
def scalarOut (N L : ℕ) := output N L (intermediate N L)
def scalarHeight (N B L : ℕ) :=
  peak N B L (intermediate N L) (midHeight N (request N B L (intermediate N L)) L)

end SymbolicRank
