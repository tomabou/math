import GMP.Queries.Posts.Steady

/-!
# The exact part of the short-height contract
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

private theorem finish {S : Type} (D : Service S) (C : Colors.Catalog D.directory n)
    (u : Front (Fin n)) (B : Board (Fin n)) (i j : Fin n) (s : S) (ok : C.valid u s)
    (acc : B.Accurate u) (reach : B.Reach i j) (req : u.Request i j)
    (pending : S → Short.Issue → Prop) (remain : S → ℕ)
    (h : let out := D.classify.run (s,keys B i j)
         out.1.1 = s ∧ out.2 ≤ C.price ∧ Access D B u i j C out.1.2 ∧
          (select D (keys B i j,s,out.1.2)).1.2.1 = s) :
    Short.Exact D B C (Short.account C remain pending u) u i j s C.price := by
  let out := D.classify.run (s,keys B i j)
  obtain ⟨eq,c,tests,same⟩ := h
  obtain ⟨done,time⟩ := tests.run ok acc req reach.level
  have decomp : out.1 = (s,out.1.2) := Prod.ext eq rfl
  let z := select D (keys B i j,s,out.1.2)
  have eval : Dispatch.probe D (s,keys B i j) = (z.1,out.2+z.2+1) := by
    change ((select D (keys B i j,out.1)).1,out.2+(select D (keys B i j,out.1)).2+1) = _
    rw [decomp]
  unfold Short.Exact
  rw [eval]
  refine ⟨done,?_⟩
  change z.2 + C.credit u z.1.2.1 ≤ _ at time
  change z.1.2.1 = s at same
  change Short.Transit _ s z.1.2.1 (out.2+z.2+1) _
  rw [same] at time ⊢
  refine ⟨ok,fun _ v => v,le_rfl,?_⟩
  change out.2 + z.2 + 1 + C.credit u s ≤ C.credit u s + _
  change out.2 ≤ _ at c
  omega

variable {D : Control f} {B : Board (Fin n)} {i j l : Fin n} {sel : ℕ}
  {ban : Ban} {w : Short.Crossing}

theorem Classified.exact (h : Classified x u D B i j) (ok : Good x u s) (acc : B.Accurate u)
    (reach : B.Reach i j) (req : u.Request i j)
    (pending : State f → Short.Issue → Prop) :
    Short.Exact (π.service D) B (x.catalog D) (Short.account (x.catalog D) (spare π) pending u)
      u i j s π.price := by
  obtain ⟨eq,c,tests⟩ := h.run ok
  exact finish _ (x.catalog D) _ _ _ _ _ ok acc reach req pending (spare π)
    ⟨eq,c,tests.access,tests.steady ok reach.level⟩

end GMP.Queries.Posts
