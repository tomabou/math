import NR15.Root.Serve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Booth
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

/-- Positions used in one call, including auxiliary columns. Position zero
is the first source, position one is reserved for an arbitrary second source. -/
structure Rack (I F : Type) where
  width : ℕ
  pegs : Finset ℕ
  first : ℕ → ℕ
  ptr : ℕ → ℕ
  root : ℕ → ℕ
  vec : ℕ → I → F
  label : ℕ → Finset I
  wire : Cable
  tone : Bool × ℤ

namespace Rack

def free (w : Rack I F) := 2*w.width

def via (w : Rack I F) := Ico 2 w.width

def driver (w : Rack I F) (K : Matrix I I F) (f g : I → F) (k : ℕ) :=
  if k = 0 then f else if k = 1 then g else emits K (w.vec (w.ptr k))

def baseRow (w : Rack I F) (K : Matrix I I F) (f : I → F) : Columns F :=
  fun i k => if k = 0 then f ⬝ᵥ w.vec i
    else if k ∈ w.via ∧ k < w.first i then w.driver K f 0 k ⬝ᵥ w.vec i else 0

def named (w : Rack I F) (K : Matrix I I F) (f : I → F) :=
  w.pegs.filter fun i => ∃ k ∈ Symbol.normal w.via, w.baseRow K f i k ≠ 0

def X (w : Rack I F) (K : Matrix I I F) (f : I → F) :=
  w.via ∩ w.named K f

def D (w : Rack I F) (K : Matrix I I F) (f : I → F) :=
  w.pegs \ w.named K f

def V (w : Rack I F) (K : Matrix I I F) (f : I → F) :=
  w.X K f ∪ w.D K f

def R (w : Rack I F) (K : Matrix I I F) (f : I → F) :=
  shell (w.V K f)

def revTone (x : Bool × ℤ) : Bool × ℤ := (!x.1,-x.2)

def line (w : Rack I F) (j : ℕ) :=
  if j = 0 then w.tone else revTone (terms w.wire (w.ptr j))

def index (w : Rack I F) (K : Matrix I I F) (f : I → F) (i : ℕ) :=
  if i ∈ w.named K f then w.root i else i

def sheet (w : Rack I F) (K : Matrix I I F) (f : I → F) : Sheet F :=
  ⟨w.free,w.named K f,w.D K f,w.baseRow K f,w.index K f,
    fun i => (w.wire i).2.1,fun j => (w.line j).1,Symbol.direct F⟩

variable {w : Rack I F}

theorem zero : w.baseRow K f i 0 = f ⬝ᵥ w.vec i := if_pos rfl
theorem one : w.baseRow K f i 1 = 0 := by simp [baseRow,via]
theorem source : w.driver K f g 0 = f := if_pos rfl
theorem probe : w.driver K f g 1 = g := by simp [driver]

theorem transit (t : i ∈ w.via) :
    w.driver K f g i = emits K (w.vec (w.ptr i)) := by
  have z := (mem_Ico.mp t).1
  simp [driver,show i ≠ 0 by omega,show i ≠ 1 by omega]

theorem row (t : j ∈ w.via) (m : j < w.first i) :
    w.baseRow K f i j = w.driver K f g j ⬝ᵥ w.vec i := by
  have z := (mem_Ico.mp t).1
  simp [baseRow,show j ≠ 0 by omega,t,m,transit t]

theorem support (t : w.baseRow K f i j ≠ 0) :
    j = 0 ∨ j ∈ w.via ∧ j < w.first i := by
  unfold baseRow at t
  split at t
  · exact Or.inl ‹_›
  split at t
  · exact Or.inr ‹_›
  exact (t rfl).elim

theorem peg (t : i ∈ w.named K f) : i ∈ w.pegs := (mem_filter.mp t).1
theorem occ (t : i ∈ w.D K f) : i ∈ w.pegs := (mem_sdiff.mp t).1
theorem uses : (w.sheet K f).named ∪ w.D K f = w.pegs :=
  union_sdiff_of_subset (filter_subset ..)
theorem ordinary (q : i ∈ w.pegs) (u : w.baseRow K f i j ≠ 0) : i ∈ w.named K f :=
  mem_filter.mpr ⟨q,j,mem_insert.mpr ((support u).imp_right And.left),u⟩

theorem silent (t : i ∈ w.D K f) : w.baseRow K f i j = 0 :=
  by_contra fun p => (mem_sdiff.mp t).2 (ordinary (occ t) p)

theorem link (t : i ∈ w.named K f) : (w.sheet K f).link i = w.root i :=
  if_pos t

end Rack

end NR15.Root.Booth
