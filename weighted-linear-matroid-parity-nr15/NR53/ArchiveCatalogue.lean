import NR53.ArchiveLocator
import NR53.ArchivePush

/-! For every cell address, including an address above the current height, an earlier pile or a valid segment explains the saved value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}

def blankEntry (F : Type) [Field F] : Entry F := ((0,0,0,0),0,(0,0),(0,0))
def noPath (F : Type) [Field F] : Path F := nil (0,0,blankEntry F)

def Describes (a : Rows F) (z : Mem (Data F)) (σ i : ℕ) (g₀ g : Pile F) (k : ℕ) :
    Option (Entry F × ℕ) → Prop
  | none => g.2.2 k = g₀.2.2 k
  | some (v,m) => Valid a σ v m ∧ g.2.2 k = load z (select a i v m)

structure History (a : Rows F) (z : Mem (Data F)) (σ t i : ℕ) (θ : Bool)
    (p : Path F) (g₀ g : Pile F) : Prop where
  sorted : Sorted p g.2.1
  size : p.1 ≤ t
  cold : θ = false → p.1 = 0
  trace : ∀ k, Describes a z σ i g₀ g k (part p k)

theorem History.initial (a : Rows F) (z : Mem (Data F)) (σ t i : ℕ) (θ : Bool) (g : Pile F) :
    History a z σ t i θ (noPath F) g g := by
  refine ⟨⟨?_,?_⟩,Nat.zero_le _,fun _ => rfl,fun k => ?_⟩
  · exact fun j h => (Nat.not_lt_zero j h).elim
  · exact fun j k _ h => (Nat.not_lt_zero k h).elim
  · rw [part_zero (show (noPath F).1 = 0 from rfl)]
    exact Eq.refl _

/-! The same address invariant covers a whole uninterrupted run and the addition of a single frame at a restart. -/

def singleClock (σ : ℕ) : Times := snoc start (0,σ)
def singleValue (x : F) := update (empty F) 0 x

/-! A book retains chronological row data and one sorted path per axis. The working snapshots supply heights and prefixes; the earlier piles remain logical data only. -/
section
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}

section

abbrev Book (F : Type) := ℕ × Rows F × Mem (Path F)
abbrev Plan (F : Type) := Mem Times × Mem (Deltas F) × Mem ℕ × Mem ℕ

def Catalogue (n : ℕ) (z : Mem (Data F)) (σ : ℕ) (r : Mem Bool)
    (s : Book F) (G₀ G : Mem (Pile F)) :=
  ∀ i < n, History s.2.1 z σ s.1 i (r i) (s.2.2 i) (G₀ i) (G i)

variable {w : Plan F} {s : Book F}

end

/-! The archived cells remain exact after the shared rows are extended, irrespective of the hidden parts of the working snapshots. -/
section
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}

def size (s : Book F) := s.2.1.1.1 + s.2.1.2.1

end

end

end NR53.Front.Archive
