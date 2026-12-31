import Rank2.Forest.Schedule
import Rank2.Internal.Bundle

/-! An affine family of Schur entries and its conversion to a width-four
predicate chart. The external index type need not carry a finite type
instance. Only indices actually occurring in the tests are used. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Merge Internal Pencil Transfer

structure Family (α : Type) (s : ℕ) (K : Type) where
  center : Fin s → K
  core : Mid s K
  base : α → K
  left : Matrix α (Line s) K
  right : Matrix (Line s) α K

variable {α K : Type} [Field K] {s u h : ℕ} {g : Gauge K}
    {y : Fin s → K} {S : Mid s K} {F : Family α s K} {l : List (Test α)}

namespace Family

def moved (F : Family α s K) (S : Mid s K) (j : α) :=
  F.base j + (F.left*S*F.right) j j

def jump (F : Family α s K) (y : Fin s → K) := scales (y-F.center)

def Holds (F : Family α s K) (l : List (Test α)) (y : Fin s → K) :=
  ∃ S, Resolves F.core (F.jump y) S ∧ Clear (F.moved S) l

def pre (F : Family α s K) (a : Atom α) (i : Line s) : K :=
  match a with
  | .ref p => F.left p i
  | _ => 0

def post (F : Family α s K) (i : Line s) (a : Atom α) : K :=
  match a with
  | .ref p => F.right i p
  | _ => 0

def chart (F : Family α s K) (l : List (Test α)) (u : ℕ) : Chart s 2 u 3 K :=
  ((F.center,F.core),(fun j => Atom.value F.base (slot l u j)),
    (fun j i => F.pre (slot l u j) i),fun i j => F.post i (slot l u j))

theorem moved_slot (F : Family α s K) (S : Mid s K) (a : Atom α) :
    Atom.value F.base a +
      (∑ j, (∑ i, F.pre a i * S i j) * F.post j a) = Atom.value (F.moved S) a := by
  cases a <;> simp [pre,post,moved,Matrix.mul_apply,Atom.value]

theorem chart_entries (F : Family α s K) (l : List (Test α)) (u : ℕ) (y : Fin s → K) :
    Merge.entries (F.chart l u) y =
      fun i => Atom.value (F.moved (res F.core (F.jump y))) (slot l u i) := by
  funext j
  simp only [Merge.entries,chart,Matrix.mul_apply,Matrix.of_apply]
  exact moved_slot F (res F.core (F.jump y)) (slot l u j)

theorem chart_holds (hw : weight l ≤ u) :
    Merge.Holds (F.chart l u) y ↔ F.Holds l y := by
  rw [Merge.Holds,chart_entries,nonzero_iff _ hw]
  constructor
  · exact fun h => ⟨_,of_regular h.1,h.2⟩
  · rintro ⟨S,hs,he⟩
    rw [hs.res_eq]
    exact ⟨hs.regular,he⟩

structure Bounded (g : Gauge K) (h : ℕ) (F : Family α s K) : Prop where
  center : Stage.Bounded g h F.center
  core : Small g h F.core
  base : ∀ p, height g (F.base p) ≤ h
  left : Small g h F.left
  right : Small g h F.right

theorem good (hf : Bounded g h F) (hh : 7 ≤ h)
    (hw : weight l ≤ u) (he : Clear F.base l) : Good g h (F.chart l u) := by
  have hz := (height_zero g).trans (by omega : 2 ≤ h)
  have ho := (height_one g).trans (by omega : 2 ≤ h)
  have hn : height g (-1) ≤ h := by
    have ht := height_sub (height_zero g) (height_one g)
    simp only [zero_sub] at ht
    exact ht.trans (by omega)
  refine ⟨⟨hf.center,hf.core⟩,?_,?_,?_,(nonzero_iff _ hw).mpr he⟩
  · intro j
    change height g (Atom.value F.base (slot l u j)) ≤ h
    cases slot l u j
    · exact hz
    · exact ho
    · exact hn
    · exact hf.base _
  · intro j i
    change height g (F.pre (slot l u j) i) ≤ h
    cases slot l u j <;> first | exact hz | exact hf.left _ _
  · intro i j
    change height g (F.post i (slot l u j)) ≤ h
    cases slot l u j <;> first | exact hz | exact hf.right _ _

end Family
end Rank2.Forest.Circuit
