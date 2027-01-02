import NR15.Root.ObservationCast

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

structure Appeal (X : Finset ℕ) (x : Sheet F) (i j : ℕ) (P Q : Finset ℕ) : Prop where
  good : Good X x
  src : i ∈ x.named
  dst : j ∈ x.named
  order : x.link j < x.link i
  left : Replay X x.cols (x.link i) i P
  right : Replay X x.cols (x.link j) j Q

def tag (x : Sheet F) (i j : ℕ) (r : F) : Tag F := (x.link i,x.link j,r)
def hi (X : Finset ℕ) (x : Sheet F) (i j : ℕ) :=
  trim X x.link x.cols (x.link i) (x.link j)
def lo (x : Sheet F) (j : ℕ) := x.cols (x.link j)
def residue (X : Finset ℕ) (x : Sheet F) (i j : ℕ) (r : F) :=
  hi X x i j - r • lo x j

variable (h₀ : Appeal X x i j P Q)
include h₀

theorem Appeal.late : x.link i ∈ x.named := h₀.good.2.mem _ h₀.src
theorem Appeal.early : x.link j ∈ x.named := h₀.good.2.mem _ h₀.dst

theorem Appeal.leftmost : Chief x.named x.link (x.link i) :=
  .leader h₀.good.2.toHeads h₀.src
theorem Appeal.rightmost : Chief x.named x.link (x.link j) :=
  .leader h₀.good.2.toHeads h₀.dst

theorem Appeal.leader₁ : x.link i ∈ x.lead := h₀.good.2.self_mem h₀.src
theorem Appeal.leader₂ : x.link j ∈ x.lead := h₀.good.2.self_mem h₀.dst

theorem Appeal.lo_live : Present (normal X) (lo x j) := h₀.good.1.normal _ h₀.early

theorem Appeal.older (m : k ∈ X) (q : hi X x i j k ≠ 0 ∨ lo x j k ≠ 0) :
    k < x.link i ∧ x.link k ≠ x.link j ∧ x.link k ≠ x.link i :=
  h₀.good.2.earlier h₀.leftmost h₀.rightmost h₀.order m q

theorem Appeal.mark (r : F) : Refer x.named (tag x i j r) :=
  ⟨h₀.late,h₀.early⟩

theorem Appeal.match_ (r : F) (t : k ∈ normal X) (m : lo x j k ≠ 0)
    (e : hi X x i j k = r * lo x j k) (u : r ≠ 0) :
    x.ink (x.link i) = x.ink (x.link j) := by
  have v : hi X x i j k ≠ 0 := by rw [e]; exact mul_ne_zero u m
  have h : x.cols (x.link i) k ≠ 0 := fun z => v (by simp [hi,trim,DP.skip,z])
  exact (h₀.good.1.match_ _ h₀.late _ t h).trans (h₀.good.1.match_ _ h₀.early _ t m).symm

theorem Appeal.diff (s : Fits x B) :
    Agree (normal X ∪ x.live) (residue X x i j r)
      (trim X x.link B (x.link i) (x.link j) - r • B (x.link j)) :=
  (s.trim h₀.good h₀.late _ _).sub (s.agree h₀.good h₀.early) _

end Sheet
end Symbol
end NR15.Root.Flag
