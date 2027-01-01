import FastLDMI.Arms.Extend

/-! # Transporting maximality across the tier construction

A larger priority level strictly lengthens a prefix without discarding
any earlier ordinary choice. The last label alone determines the
computation in a parent context.
-/
open Finset LDMI
namespace FastLDMI.Arms

variable {G L T K : Type} {J X D : G → Type} [DecidableEq G]
    [Fintype T] [Fintype L] [Field K]

structure Implements (a : Ranking G L J) (t : Finset T) (F : Flags D X J)
    (pass : (∀ i, X i) → Prop) (B : Mat (Axes T L) K) : Prop where
  alt : Alt B
  copies : a.toTrack.Copies B
  levels : ∀ i v, (F i).level v = a.height i v
  valid : ∀ d, Reg B (axes t d) → ∀ x ∈ d, a.live x
  gate : ∀ d j, a.toTrack.Prefix d → a.Encoded d j →
    (Reg B (axes t (a.toTrack.top d)) ↔ pass (F.virtual j))

namespace Implements
variable [DecidableEq L] [DecidableEq T] {a : Ranking G L J}
    {t : Finset T} {F : Flags D X J} {pass : (∀ i, X i) → Prop}
    {B : Mat (Axes T L) K} {d : Finset L} {j k : ∀ i, J i}
    (c : Implements a t F pass B)
include c

theorem read (r : Reg (a.toTrack.wire B) (axes t d)) :
    a.toTrack.Prefix d ∧ ∃ j, a.Encoded d j ∧ pass (F.virtual j) := by
  obtain ⟨p,s⟩ := (Track.reg_iff c.alt c.copies).mp r
  obtain ⟨k,e⟩ := Ranking.decode p (c.valid _ s)
  exact ⟨p,k,e,(c.gate d k p e).mp s⟩

theorem build (p : a.toTrack.Prefix d) (r : a.Encoded d j) (h : pass (F.virtual j)) :
    Reg (a.toTrack.wire B) (axes t d) :=
  (p.collapse c.alt c.copies).mpr ((c.gate d j p r).mpr h)

theorem extend (p : a.toTrack.Prefix d) (r : a.Encoded d j) (h : F.ge j k)
    (x : pass (F.virtual k)) :
    ∃ e, d ⊆ e ∧ a.Encoded e k ∧ Reg (a.toTrack.wire B) (axes t e) := by
  have u : a.Up j k := by
    intro i
    rcases h i with s|s
    · exact .inl s
    right; rw [←c.levels,←c.levels]; exact s
  obtain ⟨e,y,w,q⟩ := Ranking.grow p r u
  exact ⟨e,y,q,c.build w q x⟩

theorem maximal (p : a.toTrack.Prefix d) (r : a.Encoded d j)
    (m : ∀ e, d ⊆ e → Reg (a.toTrack.wire B) (axes t e) → e = d) :
    F.maxAt pass j := by
  intro k h x
  obtain ⟨e,s,q,y⟩ := c.extend p r h x
  have := m e s y
  subst e
  exact q.unique r

theorem exists_iff :
    (∃ d, Reg (a.toTrack.wire B) (axes t d)) ↔ ∃ j, pass (F.virtual j) := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨_,j,_,w⟩ := c.read h
    exact ⟨j,w⟩
  rintro ⟨j,w⟩
  obtain ⟨d,p,r⟩ := a.generate j
  exact ⟨_,c.build p r w⟩

end Implements
end FastLDMI.Arms
