import GMP.Queries.Posts.Exact

/-!
# The budget of one interrupted descent

A single directory probe costs at most `price`. In the short
regime a single deletion, merger or repair pays for a complete
interrupted descent. We distinguish the two bounds explicitly.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

def Plan.descent (π : Plan f n) (height : ℕ) := (6*π.price+66)*(height+1)

theorem Plan.step_le (π : Plan f n) (height : ℕ) : π.price ≤ π.descent height := by
  rw [descent,Nat.mul_succ]
  omega

noncomputable def Date.short (x : Date π) (D : Control f) (height : ℕ) :
    Colors.Catalog (π.service D).directory n where
  level := π.level
  valid := Good x
  credit := credit x
  price := π.descent height
  remove := by
    intro u s h i keep
    obtain ⟨ok,pay⟩ := (x.catalog D).remove u s h i keep
    exact ⟨ok,pay.trans (Nat.add_le_add_left (π.step_le height) _)⟩
  combine := by
    intro u s h i j r e
    obtain ⟨ok,pay⟩ := (x.catalog D).combine u s h i j r e
    exact ⟨ok,pay.trans (Nat.add_le_add_left (π.step_le height) _)⟩

end GMP.Queries.Posts
