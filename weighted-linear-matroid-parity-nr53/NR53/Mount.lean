import NR53.BeginWire

/-! P.5. First perform the local shear, then move the exposed
pivot away by the branch length. The new opposite axis stays
at the common center of the children. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {G : Set I} {d : ℕ}
variable {L : Set V} {D : Cuts E V} {i k : I}
  {w : I → ℤ} {root : I → I} {u t : ℤ} {m : V → F}
variable {b : I → I} {M : Matrix I I F → Matrix I I F}
variable {T : Board F I E V}
namespace Board

section

structure Shears (s p : I → ℤ) (a : I → I) (j : I) (c : I → F) : Prop where
  sign : s j = 1 ∨ s j = -1
  near : ∀ i, c i ≠ 0 → a i = a j ∧ s i = s j ∧ p j ≤ p i

def piece (T : Board F I E V) (a : I → I) (j : I) : Set V :=
  {x | a (T.anchor x) = a j}

def spread (p : I → ℤ) (a : I → I) (j : I) (d : ℕ) (i : I) :=
  if a i = a j then if i = j then p i + d else p i - d else p i

def build (T : Board F I E V) (s p : I → ℤ) (a : I → I) (j : I) (c : I → F) (d : ℕ) :
    Board F I (Option E) (Extended V) where
  toFieldBook := T.toFieldBook.decorate (T.piece a j) d (s j) (p j) (embed T.port (wiredPivot j c))
  port := promote T.port j
  anchor := Skew.cons j (Skew.cons j T.anchor)

omit [DecidableEq I] in
theorem single_alt (h : Alt B) (j : I) (c : I → F) : Alt (singleShear j c B) := by
  apply Wedge.alt_of_entries
  · intro i
    simp only [singleShear,of_apply,h.diagonal i,h.entry j i]
    ring
  intro i k
  simp only [singleShear,of_apply]
  rw [h.entry i k,h.entry i j,h.entry j k]
  ring

omit [Fintype I] in
theorem Shears.near' (q : Shears s p a j c) (i : I) (v : wiredPivot j c i ≠ 0) :
    a i = a j ∧ s i = s j ∧ p j ≤ p i := by
  by_cases g : i = j
  · simp [g]
  exact q.near i (by simpa [wiredPivot,axis,g] using v)

end

/-! A saved shift changes the depth at precisely the unpromoted
physical positions in that part. -/
section
variable (h : T.Valid s w root a p M)

include h

omit h [Field F] [Fintype E] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem held_joint (j : I) (x : Extended V)
    (v : x ∈ (T.cuts.extend (T.piece a j) d).part none) :
    a (Skew.cons j (Skew.cons j T.anchor) x) = a j := by
  rcases v with rfl|⟨y,u,rfl⟩
  · rfl
  exact u

end

end Board

end NR53.Phys
