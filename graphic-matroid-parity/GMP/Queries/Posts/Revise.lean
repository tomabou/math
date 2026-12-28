import GMP.Queries.Posts.Rate

/-!
# Implementing a one-row repair

The caller supplies the geometric calculation of the new pair.
Before inserting that pair, a repair reads the old records of
the specified slot and the current name of its color. Both
reads, the numerical calculation and the two changes to the
active multiset are covered by the same decrease.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

abbrev OpenAt (R : Type) := ArrayOf R → Short.Issue → Prop

structure Extras (f : System R Y) where
  kind : Local Y Dispatch.Keys (ℕ × ℕ)
  revise : Local Y (Short.Issue × Duo R) (Duo R)

variable {D : Control f} {A : Extras f} {U : OpenAt R} {i : Fin n}
  {t : Short.Issue} {B : Board (Fin n)} {L : Short.Guide B}

def revise (r : R) (A : Extras f) (z : State f × Short.Issue) : Run (State f) :=
  Cost.bind (Cost.read z.1.2.1.2 z.2.2.1 (blank r)) fun old =>
  Cost.bind (frame (port f A.revise).run (z.2.2.1,z.1,z.2,old)) fun p =>
  replace f r (p.2.1,p.1,p.2.2)

theorem revise_checked (r : R) (A : Extras f) (e : Scalar Bit R) :
    Checked Bit (revise r A) := by
  unfold revise blank
  certify_cost [(port f A.revise).checked,replace_checked f r e]

def Extras.tools (A : Extras f) (D : Control f) (r : R) (e : Scalar Bit R) :
    Short.Tools (State f) where
  cross := ⟨cross f r D.read,cross_checked f r D.read e⟩
  repair := ⟨Posts.revise r A,revise_checked r A e⟩
  kind := port f A.kind

abbrev Plan.tools (π : Plan f n) (D : Control f) (A : Extras f) :=
  A.tools D π.r π.scalar

def pending (U : OpenAt R) (s : State f) (t : Short.Issue) :=
  (Registry.probe (s,t.2.1)).1.1 = true ∧ U s.2.1.2 t

theorem Holds.pending (e : Holds x u s y a φ k) (slot : t.2.1 = i.val) :
    Posts.pending U s t ↔ u.keep i = true ∧ U a t := by
  simp only [Posts.pending,slot,e.reg.probe,e.data]

def Repairs (x : Date π) (A : Extras f) (U : OpenAt R) (height : ℕ) (L : Short.Guide B) :=
  ∀ y a, x.config y → x.labels a → ∀ t, U a t → L.justified t →
    ∃ (i : Fin n) (d : Duo R) (c : ℕ), t.2.1 = i.val ∧
      Reads A.revise y (t,table π.r a i.val) d c ∧ x.labels (a.setIfInBounds i.val d) ∧
      π.remaining (a.setIfInBounds i.val d) < π.remaining a ∧
      π.repair+(c+4+(π.descent height+80)) ≤ π.savings

theorem Repairs.run {height : ℕ} (law : Repairs x A U height L) (ok : Good x u s) (live : pending U s t)
    (use : L.justified t) :
    let z := revise π.r A (s,t)
    Good x u z.1 ∧ spare π z.1 < spare π s ∧
    z.2 + credit x u z.1 + (π.descent height+80) ≤ credit x u s := by
  obtain ⟨y,a,φ,h⟩ := ok.unpack
  have atSlot := live.2
  rw [h.data] at atSlot
  obtain ⟨i,d,c,slot,read,next,dec,bill⟩ := law y a h.env h.table t atSlot use
  have kept := ((h.pending slot).mp live).1
  obtain ⟨same,cost⟩ := h.call read
  obtain ⟨out,lt,pay⟩ := h.replace_paid kept d next dec bill
  simp only [revise,Cost.read,Cost.bind,frame,h.data,slot]
  unfold Classes.table at same cost
  simp only [same]
  exact ⟨out,lt,by omega⟩

end GMP.Queries.Posts
