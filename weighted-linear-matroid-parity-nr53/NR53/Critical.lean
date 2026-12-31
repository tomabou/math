import NR53.Motion
import NR53.Observe

/-! W.3. Finite integer endpoints. The minima here are proof objects.
Computing their values requires an actual search. A table of values
indexed by subsets is never supplied to a program. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w c : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J K Z : Selection p} {S T : Selection r} {k : Fin v} {d a : ℕ}

def Coherent (D : Prices r e) (S : Selection r) :=
  ∀ x ∈ S, ∀ y ∈ S, Even (D.price x + D.price y + D.dist x y)

theorem Coherent.restrict (h : Coherent D S) (s : T ⊆ S) : Coherent D T :=
  fun x hx y hy => h x (s hx) y (s hy)

namespace Locations

theorem Local.even (l : G.Local A B S k J T) (g : G.Fits D) (a : Coherent D S)
    (c : Fin p → ℤ) (Z : Selection p) :
    Even (slack (markedCost c Z) D B S J T) := by
  obtain ⟨x,y,ne,eq,hx,hy⟩ := l.coords
  have hxS : x ∈ S := (mem_sdiff.mp (show x ∈ S \ T by simp [eq])).1
  have hyS : y ∈ S := (mem_sdiff.mp (show y ∈ S \ T by simp [eq])).1
  have m := a x hxS y hyS
  rw [g.zero (hx.trans hy.symm),add_zero,even_iff_two_dvd] at m
  rw [slack_formula l.aug.2.1,marked_formula,marked_formula,eq,
    show cost D.price {x,y} = D.price x + D.price y by simp [cost,ne],even_iff_two_dvd]
  omega

theorem Local.positive (l : G.Local A B S k J T) (g : G.Fits D) (a : Coherent D S)
    (h : Feasible A (markedCost c Z) D B S)
    (done : Exhausted A (markedCost c Z) D B S) :
    2 ≤ slack (markedCost c Z) D B S J T := by
  have nonneg := (D.nonneg S T).trans (h.lower _ _ l.aug.2.1 l.aug.1)
  have nonzero : slack (markedCost c Z) D B S J T ≠ 0 :=
    fun eq => h.exhausted_iff.mp done _ _ ⟨l.aug.1,l.aug.2.1,eq⟩ l.aug
  have := even_iff_two_dvd.mp (l.even g a c Z)
  omega

def Room (G : Locations r e v) (A : Mat F r p) (w : Fin p → ℤ)
    (D : Prices r e) (B : Selection p) (S : Selection r) (k : Fin v) (d : ℕ) :=
  (∀ i ∈ G.star k, d ≤ D.len i) ∧ G.Allows A w D B S k d

theorem Room.mono (u : G.Room A w D B S k d) (le : a ≤ d) :
    G.Room A w D B S k a :=
  ⟨fun i hi => le.trans (u.1 _ hi),fun J T y => by have := u.2 J T y; omega⟩

theorem zero_room (h : Feasible A w D B S) (G : Locations r e v) (k : Fin v) :
    G.Room A w D B S k 0 :=
  ⟨fun _ _ => Nat.zero_le _,fun J T l => by
    simpa using (D.nonneg S T).trans (h.lower _ _ l.aug.2.1 l.aug.1)⟩

theorem first_room (g : G.Fits D) (a : Coherent D S)
    (h : Feasible A (markedCost c Z) D B S) (done : Exhausted A (markedCost c Z) D B S)
    (k : Fin v) : G.Room A (markedCost c Z) D B S k 1 :=
  ⟨g.positive k,fun _ _ l => by simpa using l.positive g a h done⟩

theorem finite (g : G.Fits D) (x : Completed A B S) (full : Completed A K ∅)
    (access : (G.star k).Nonempty ∨ ∃ i ∈ S, G.site i = k) (w : Fin p → ℤ) :
    ∃ n, ¬G.Room A w D B S k n := by
  by_cases ne : (G.star k).Nonempty
  · obtain ⟨i,hi⟩ := ne
    exact ⟨D.len i + 1,fun y => Nat.not_succ_le_self _ (y.1 i hi)⟩
  obtain ⟨i,hi,eq⟩ := access.resolve_left ne
  obtain ⟨J,T,y,_⟩ := each_unit_has_partner x full hi
  have all (j : Fin r) : G.site j = k := by
    rw [← eq]
    by_contra! hn
    obtain ⟨u,h,_⟩ := g.separate i j hn.symm
    exact ne ⟨u,eq ▸ h⟩
  have l : G.Local A B S k J T := ⟨y,fun j _ => all j⟩
  refine ⟨(slack w D B S J T).toNat + 1,fun u => ?_⟩
  have := u.2 J T l
  omega

structure Critical (G : Locations r e v) (A : Mat F r p) (w : Fin p → ℤ)
    (D : Prices r e) (B : Selection p) (S : Selection r) (k : Fin v) (d : ℕ) : Prop where
  pos : 0 < d
  room : G.Room A w D B S k d
  event : (∃ i ∈ G.star k, D.len i = d) ∨
    ∃ J T, G.Local A B S k J T ∧ slack w D B S J T = 2*(d:ℤ)

theorem endpoint (g : G.Fits D) (a : Coherent D S)
    (h : Feasible A (markedCost c Z) D B S) (done : Exhausted A (markedCost c Z) D B S)
    (full : Completed A K ∅) (access : (G.star k).Nonempty ∨ ∃ i ∈ S, G.site i = k) :
    ∃ d, G.Critical A (markedCost c Z) D B S k d := by
  classical
  let w := markedCost c Z
  have bad := finite g h.basis full access w
  let n := Nat.find bad
  have no : ¬G.Room A w D B S k n := Nat.find_spec bad
  have one : G.Room A w D B S k 1 := first_room g a h done k
  have two : 2 ≤ n := by by_contra! lt; exact no (one.mono (by omega))
  have yes : G.Room A w D B S k (n-1) := by
    by_contra! hn
    have : n ≤ n-1 := Nat.find_min' bad hn
    omega
  refine ⟨n-1,by omega,yes,?_⟩
  by_contra! none
  apply no
  constructor
  · intro i hi
    have := yes.1 i hi
    have := none.1 i hi
    omega
  · intro J T l
    have lo := yes.2 J T l
    have ne := none.2 J T l
    have ev := even_iff_two_dvd.mp (l.even g a c Z)
    unfold w at *
    omega

end Locations
end NR53
