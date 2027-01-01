import FastLDMI.Audit.Sites.Put
import FastLDMI.Blocking.Pipe.Tree.Expand

/-!
Explicit traversal for the entry point of the blocking tree. The list
`indices` is read once by `enumerate`. The balanced recursion, any
nested engine builds and all installations receive its filtered result
or a pointer to one of its descendants. Neither a recursive call nor
`PutRows` has access to the axis. Projection forgets the pointers.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}


open FastLDMI.Blocking FastLDMI.Blocking.Tree FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Numeric Numeric.Power
open Control
open MM.Schur (Sq)
noncomputable section

variable [DecidableEq K] {N b c t : ℕ} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S : Finset (Fin N)} {L : List (Label (Fin N) K)}
  {ll : List (Tree.Group N K)} {z z' : Physical N K} {xs : List (Header N K)}

def openFee (j m t : ℕ) := fields 1 + callWith 2 + j + callWith 6 + m +
  callWith 7 + t + produce 3

inductive ExpandRows (indices : List (Fin N)) (g : Fin N → Fin N) (B : Sq K N) (k : ℕ)
    (S : Finset (Fin N)) (b : ℕ) (z : Physical N K) :
    List (Header N K) → ℕ → Physical N K → ℕ → Prop
  | run {ys j L m xs c z₁ t} : enumerate S indices = ⟨ys,j⟩ →
      FreshRows g B k ys L m → PutRows g B k L b z xs c z₁ t →
      ExpandRows indices g B k S b z xs c z₁ (openFee j m t)

theorem FreshRows.frames {ys : List (Fin N)} (bound : N ≤ 2^k)
    (clean : Arms.Clean g B S) (q : FreshRows g B k ys L m) (e : ys = order axis S) :
    ∀ a ∈ L, InFrame axis g B a := by
  obtain ⟨u,v⟩ := q.exact e
  have h := (u.correct clean ((card_le_univ _).trans (by simpa using bound))).1
  intro a i
  have x : a.site ∈ project L := List.mem_map_of_mem i
  exact ⟨v _ i,h.march.clean_site clean x,(h.march.member x).1⟩

theorem expand_iff (bound : N ≤ 2^k) (clean : Arms.Clean g B S) :
    Expand axis g B k S b z ll c z' m ↔
      ∃ xs, ExpandRows axis.indices g B k S b z xs c z' m ∧ xs.map Header.view = ll ∧
        ∀ x ∈ xs, Header.Valid x axis := by
  constructor
  · intro q
    cases q with
    | run e r p =>
      obtain ⟨L,w,rfl,_⟩ := (fresh_iff e).mp r
      obtain ⟨xs,y,h,v⟩ := (install_iff bound (w.frames bound clean e)).mp p
      exact ⟨_,.run rfl w y,h,v⟩
  rintro ⟨xs,q,rfl,v⟩
  cases q with
  | @run ys j L m xs c z₁ t e w y =>
    have a : (enumerate S axis.indices).value = order axis S := (enumerate_spec _ _).1
    have h : ys = order axis S := by rw [e] at a; exact a
    have i := (install_iff (b:=b) (z:=z) (c:=c) (z':=z') (m:=t) (ll:=xs.map Header.view)
      bound (w.frames bound clean h)).mpr ⟨_,y,rfl,v⟩
    have f := Expand.run a (w.exact h).1 i
    unfold expandWork at f
    rw [e] at f
    exact f

end
end FastLDMI.Audit.Sites
