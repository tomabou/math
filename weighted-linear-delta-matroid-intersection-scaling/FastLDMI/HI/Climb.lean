import FastLDMI.HI.Branch

/-!
# Locating the first common block

Only the two current endpoints and two growing sets of block indices
are needed. The climb pops the larger parent rank first, stops when the
owners coincide or both endpoints are roots, and uses linear fuel.
-/
namespace FastLDMI.HI
open Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] {B : Board T I R K} {d n : ℕ}
    {a b c e g x y u v : V T I R} {P Q H : Finset (V T I R)}

structure ForkOut (U : Type) where
  c : U
  g : U
  left : Finset U
  right : Finset U

namespace ForkOut
variable {U : Type} [DecidableEq U]

def stop (u v : U) : ForkOut U := ⟨u,v,∅,∅⟩
def addL (e : U) (r : ForkOut U) := { r with left := insert e r.left }
def addR (e : U) (r : ForkOut U) := { r with right := insert e r.right }

end ForkOut

namespace Board
variable (B : Board T I R K)

def priority (u : V T I R) : ℕ :=
  if B.owner u ∈ B.heads then B.height (B.owner u) + 1 else 0

def climb : ℕ → V T I R → V T I R → ForkOut (V T I R)
  | 0, u, v => .stop u v
  | n+1, u, v =>
    if B.owner u = B.owner v then .stop u v
    else if B.priority u = 0 ∧ B.priority v = 0 then .stop u v
    else if B.priority v ≤ B.priority u then
      (climb n (B.parent (B.owner u)) v).addL (B.owner u)
    else
      (climb n u (B.parent (B.owner v))).addR (B.owner v)

def below (u : V T I R) : ℕ := (B.active.filter (fun x => B.rank x ≤ B.rank u)).card

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Fintype T] in
theorem fewer (hu : u ∈ B.active) (lt : B.rank x < B.rank u) : B.below x < B.below u := by
  apply card_lt_card
  constructor
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans lt.le⟩
  intro bad
  exact lt.not_ge (mem_filter.mp (bad (mem_filter.mpr ⟨hu,le_rfl⟩))).2

end Board

namespace Forest
variable [Field K] (forest : Forest B d)
include forest

theorem climb_spec (hu : u ∈ B.active) (hv : v ∈ B.active)
    (fuel : B.below u + B.below v < n) :
    let r := B.climb n u v
    Fork B u v r.c r.g r.left r.right := by
  induction n generalizing u v with
  | zero => omega
  | succ n ih =>
    have pop {i j : V T I R} (hi : i ∈ B.active)
        (le : B.priority j ≤ B.priority i) (nz : B.priority i ≠ 0) :
        B.owner i ∈ B.heads ∧ B.below (B.parent (B.owner i)) < B.below i ∧
        (B.owner j ∈ B.heads → B.height (B.owner j) ≤ B.height (B.owner i)) := by
      have he : B.owner i ∈ B.heads := by
        by_contra bad
        simp [Board.priority,bad] at nz
      refine ⟨he,B.fewer hi (forest.smaller hi he),?_⟩
      intro hj
      simpa [Board.priority,he,hj] using le
    rw [Board.climb]
    split
    · exact ⟨.nil hu,.nil hv,(disjoint_empty_left _),.inl ‹_›⟩
    rename_i ne
    split
    · rename_i zero
      have root {i : V T I R} (hi : i ∈ B.active) (z : B.priority i = 0) : AtRoot i := by
        by_contra bad
        simp [Board.priority,forest.branch hi bad] at z
      exact ⟨.nil hu,.nil hv,(disjoint_empty_left _),.inr ⟨root hu zero.1,root hv zero.2⟩⟩
    rename_i nz
    split
    · rename_i le
      obtain ⟨he,lt,take⟩ := pop hu le (by omega)
      have sub := ih (forest.outer _ he).parent hv (by omega)
      exact Fork.up forest sub hu he ne take
    · rename_i lt
      obtain ⟨he,k,take⟩ := pop hv (le_of_not_ge lt) (by omega)
      have sub := ih hu (forest.outer _ he).parent (by omega)
      exact (Fork.up forest sub.flip hv he (Ne.symm ne) take).flip

theorem climb [Fintype I] [Fintype R] (hu : u ∈ B.active) (hv : v ∈ B.active) :
    let r := B.climb (2 * Fintype.card (V T I R) + 1) u v
    Fork B u v r.c r.g r.left r.right := by
  apply forest.climb_spec hu hv
  have bd (x : V T I R) : B.below x ≤ Fintype.card (V T I R) := card_le_univ _
  have := bd u
  have := bd v
  omega

end Forest
end FastLDMI.HI
