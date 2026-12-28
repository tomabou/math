import GMP.Queries.Posts.Fixed

/-!
# Exact probes preserve pairings

The comparison procedures may in general update a directory
during a search. For the two-channel directory each actual call
restores the complete state. This keeps every pending report
available for a later repair.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

variable {D : Control f} {B : Board (Fin n)} {i j l : Fin n} {sel : ℕ}
  {ban : Ban} {w : Short.Crossing}

theorem FullSearch.steady (h : FullSearch x u D.read B i j) (ok : Good x u s) :
    (ordinary (π.service D) (s,keys B i j)).1.2.1 = s := by
  exact ordinary_fixed _ _ _ fun a ha b => ((h a ha b).run (D := D) ok).1

theorem BasicSearch.steady (h : BasicSearch x u D.read B i j) (ok : Good x u s) :
    (restricted (π.service D) (s,keys B i j)).1.2.1 = s := by
  apply limited_fixed _ _ _ (lookup B u i j)
  · obtain ⟨eq,_,p⟩ := h.inside.run (D := D) (sel := 1) ok rfl
    exact ⟨eq,p⟩
  · intro a keep nz
    exact ((h.outside a keep nz).run (D := D) (sel := 0) ok rfl).1

theorem Cases.steady {tag : Bool × Bool} (h : Cases x u D.read B i j tag)
    (ok : Good x u s) (lev : B.level i = B.level j) :
    (select (π.service D) (keys B i j,s,tag)).1.2.1 = s := by
  unfold Cases at h
  simp only [select,branch,ret]
  split at h
  · next a =>
    simp only [a,ite_true]
    split at h
    · next b =>
      simp only [b,ite_true]
      have key : ((keys B i j).1,(keys B i j).2.2,(keys B i j).2.1) = keys B j i := by
        simp [keys,lev]
      rw [key]
      exact h.steady ok
    · next b =>
      simp only [b,Bool.false_eq_true,ite_false]
      exact h.steady ok
  · next a =>
    simp only [a,Bool.false_eq_true,ite_false]
    exact h.steady ok

end GMP.Queries.Posts
