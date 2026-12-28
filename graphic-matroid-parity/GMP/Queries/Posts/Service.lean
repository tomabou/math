import GMP.Queries.Posts.Answers
import GMP.Panels.ProbeSpec

/-!
# Classified access to an exact panel
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

variable {D : Control f} {B : Board (Fin n)} {i j l : Fin n} {sel : ℕ}
  {ban : Ban} {w : Short.Crossing}

theorem Same.bound {z : State f} {a : ℕ} (h : z = s) (l : a ≤ π.price) :
    a + credit x u z ≤ credit x u s + π.price := by rw [h]; omega

theorem FullSearch.access (h : FullSearch x u D.read B i j) :
    RegularAccess (π.service D) B u i j (x.catalog D) := by
  refine ⟨⟨?_⟩,?_⟩
  · intro s ok a limit ban
    obtain ⟨eq,_,law⟩ := (h a limit ban).run (D := D) ok
    exact ⟨eq.symm ▸ ok,law⟩
  · intro s ok a limit ban
    obtain ⟨eq,c,_⟩ := (h a limit ban).run (D := D) ok
    exact Same.bound eq c

theorem BasicSearch.access (h : BasicSearch x u D.read B i j) :
    LimitedAccess (π.service D) B u i j (x.catalog D) := by
  refine ⟨h.forced,h.confined,?_,?_⟩
  · intro s ok
    obtain ⟨eq,c,law⟩ := h.inside.run (D := D) (sel := 1) ok rfl
    exact ⟨eq.symm ▸ ok,law,Same.bound eq c⟩
  · intro s ok a keep nz
    obtain ⟨eq,c,law⟩ := (h.outside a keep nz).run (D := D) (sel := 0) ok rfl
    exact ⟨eq.symm ▸ ok,law,Same.bound eq c⟩

def Cases (x : Date π) (u : Front (Fin n)) (p : Decode R Y)
    (B : Board (Fin n)) (i j : Fin n) (tag : Bool × Bool) : Prop :=
  if tag.1 then
    if tag.2 then BasicSearch x u p B j i else BasicSearch x u p B i j
  else FullSearch x u p B i j

theorem Cases.access {tag : Bool × Bool} (h : Cases x u D.read B i j tag) :
    Access (π.service D) B u i j (x.catalog D) tag := by
  unfold Cases at h
  unfold Access
  split at h
  · next a =>
    rw [ite_eq_left a]
    split at h
    · next b => rw [ite_eq_left b]; exact h.access
    · next b => rw [ite_eq_right b]; exact h.access
  · next a => rw [ite_eq_right a]; exact h.access

def Classified (x : Date π) (u : Front (Fin n)) (D : Control f)
    (B : Board (Fin n)) (i j : Fin n) : Prop :=
  ∀ y, x.config y → ∃ tag, Reads D.pair y (keys B i j) tag π.price ∧ Cases x u D.read B i j tag

theorem Classified.run (h : Classified x u D B i j) (ok : Good x u s) :
    let z := (π.service D).classify.run (s,keys B i j)
    z.1.1 = s ∧ z.2 ≤ π.price ∧ Cases x u D.read B i j z.1.2 := by
  obtain ⟨_,_,_,a⟩ := ok.unpack
  obtain ⟨tag,v,test⟩ := h _ a.env
  obtain ⟨out,cost⟩ := a.call v
  change ((port f D.pair).run _).1.1 = s ∧ _ ∧ Cases _ _ _ _ _ _ ((port f D.pair).run _).1.2
  rw [out]
  exact ⟨rfl,cost,test⟩

theorem Date.supports (x : Date π) (D : Control f) (B : Board (Fin n)) (levels : π.level = B.level)
    (tests : ∀ u, x.base.Refines u → B.Accurate u → ∀ i j, B.Reach i j → u.Request i j →
      0 < B.level i → Classified x u D B i j) :
    Supports (π.service D) B (x.catalog D) := by
  refine ⟨levels,?_⟩
  intro u s ok acc i j reach req pos
  obtain ⟨_,_,_,a⟩ := Good.unpack ok
  obtain ⟨eq,price,cls⟩ := (tests u a.lower acc i j reach req pos).run ok
  exact ⟨eq.symm ▸ ok,cls.access,Same.bound eq price⟩

end GMP.Queries.Posts
