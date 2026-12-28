import GMP.Hues.Rows
import GMP.Hues.Plan

/-!
# One cursor pair per private class

The rate is chosen only as a multiplier in the proof of amortization.
No procedure takes it as an input or reads any of the credits below.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Near GMP.Near.Prefix GMP.Reduction.ArrayCode

abbrev Roster := Sparse × Links × Table
abbrev Console := (Links × Hues.State) × Table

theorem rate_exists : ∃ A, ∀ {N} {u : Front (Fin N)} {z : Hues.State} {r : Links},
    Points (entries u z) r → ∀ d : Directory,
    Laws base.layer (((entries u z).indirect r).layer d A) (2*A+12) := by
  obtain ⟨M,N,h⟩ := bound base
  exact ⟨rate M N 10,fun {_ _ _ _} ok d => Laws.layer h (base_laws ok) d⟩

noncomputable def factor := rate_exists.choose
noncomputable def bank (x : Roster) := factor*total x.2.2

variable {N : ℕ} {u v : Front (Fin N)} {z : Hues.State} {a : Data}
  {r : Links} {d : Directory} {g : Array ℕ} {s : Sparse} {x : Roster}

def field (u : Front (Fin N)) (z : Hues.State) (r : Links) := (entries u z).indirect r

noncomputable def lists (u : Front (Fin N)) (z : Hues.State) (r : Links) (d : Directory) :=
  (field u z r).layer d factor

structure Live (a : Data) (u : Front (Fin N)) (x : Roster) (g : Array ℕ) (d : Directory) : Prop where
  size : a.size = N
  layout : Layout a x.1 g x.2.1 d
  stored : ∀ z, Stored (field u z x.2.1) d x.2.2

def Ready (a : Data) (u : Front (Fin N)) (x : Roster) := ∃ g d, Live a u x g d

theorem Layout.points (l : Layout a s g r d) (e : a.size = N) (u : Front (Fin N))
    (z : Hues.State) : Points (entries u z) r := by
  intro i hi
  rw [l.sorted.perm.size] at hi
  exact (l.sorted.perm.valid i hi).trans_eq e

theorem Layout.listed (l : Layout a s g r d) (u : Front (Fin N)) (z : Hues.State) :
    Listed (field u z r) d :=
  l.spans.listed _ (l.sorted.index.top.trans l.sorted.perm.size.symm).le

theorem Layout.mass (l : Layout a s g r d) : Prefix.mass d = a.size :=
  l.spans.mass.trans l.sorted.index.top

theorem Live.laws (h : Live a u x g d) (z : Hues.State) :
    Laws base.layer (lists u z x.2.1 d) (2*factor+12) :=
  rate_exists.choose_spec (h.layout.points h.size u z) d

theorem Live.colors (h : Live a u x g d) (z : Hues.State) :
    Prefix.Colors access.palette.indirect.layer (lists u z x.2.1 d) N (key u) :=
  ((palette u z).indirect (h.layout.points h.size u z)).layer d factor

theorem Live.later (h : Live a u x g d) (ref : u.Refines v) :
    Live a v x g d :=
  ⟨h.size,h.layout,fun z => (h.stored z).later
    ((later_entries ref z z).indirect (h.layout.points h.size u z))⟩

theorem Ready.later (h : Ready a u x) (ref : u.Refines v) : Ready a v x := by
  obtain ⟨g,d,l⟩ := h
  exact ⟨g,d,l.later ref⟩

end GMP.Hues.Private
