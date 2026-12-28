import GMP.Queries.Marks.Reset

/-!
# Journal lengths charged to individual updates

No bound on the degree of a vertex is needed. There are at most
three calls produced by each patch, including the joining record.
-/

namespace GMP.Queries.Marks

open GMP.Cost GMP.Structures GMP.Structures.Mutations Net
open Digit.Dynamic
open Keys (Label)

variable {A S Y : Type} {p : Handler A S} {k : S → ℕ} {c d : ℕ}

def Growth (p : Handler A S) (k : S → ℕ) (c : ℕ) :=
  ∀ s x, k (p (s,x)).1 ≤ k s + c

theorem Growth.opt (g : Growth p k c) (s : S) (x : Maybe A) (b : Bool) :
    k (Mutations.opt p b (s,x)).1 ≤ k s + c := by
  cases e : x.1
  · simp [Mutations.opt,branch,ret,e]
  · simpa [Mutations.opt,branch,ret,e] using g s (b,x.2)

theorem Growth.patch (g : Growth p k c) (s : S) (x : Patch A) :
    k (applyPatch p (s,x)).1 ≤ k s + 3*c := by
  let a := (Mutations.opt p false (s,x.1)).1
  let b := (Mutations.opt p false (a,x.2.1)).1
  have first : k a ≤ k s+c := g.opt _ _ _
  have next : k b ≤ k a+c := g.opt _ _ _
  have last := g.opt b x.2.2 true
  change k (Mutations.opt p true (b,x.2.2)).1 ≤ _
  omega

theorem mark_growth : Growth (mark (A := A)) (fun t => t.2.size) 1 := by
  intro s x
  change (s.2.push x).size ≤ s.2.size+1
  simp

def overhead : ℕ → ℕ
  | 0 => 0
  | d+1 => 3+3*overhead d

theorem load_change (t : Keys.Test (Label d A) Y) :
    Growth (move d t) (load d) (overhead d) := by
  induction d generalizing A with
  | zero => exact fun _ _ => le_rfl
  | succ d ih =>
    intro s x
    let y := (change (s.1,x)).1.2
    have a := mark_growth.patch s.2.1 y.1
    have b := (ih t).patch s.2.2 y.2
    change (applyPatch mark (s.2.1,y.1)).1.2.size +
      load d (applyPatch (move d t) (s.2.2,y.2)).1 ≤
      s.2.1.2.size + load d s.2.2 + (3+3*overhead d)
    omega

end GMP.Queries.Marks
