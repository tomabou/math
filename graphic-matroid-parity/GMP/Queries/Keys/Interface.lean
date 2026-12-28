import GMP.Structures.Auto
import GMP.Structures.Polynomial
import Mathlib.Algebra.Field.ZMod

/-!
# A shared index for two families of records

A row and a query generate keys under the same sequence of tags.
There is a match when both are enabled and their keys coincide
at one tag. Keys have a fixed shape, and coordinates are accessed
separately. The number of tags and the number of operations per
tag are polynomial in the coordinate width.
-/

namespace GMP.Queries.Keys

open GMP.Cost GMP.Structures

abbrev Bit := ZMod 2

inductive Format where
  | atom
  | pair (a b : Format)

namespace Format

def Data : Format → Type
  | atom => ℕ
  | pair a b => Data a × Data b

def zero : (k : Format) → k.Data
  | atom => (0 : ℕ)
  | pair a b => (zero a,zero b)

def Within (h : ℕ) : (k : Format) → k.Data → Prop
  | atom, x => Nat.lt x ((2:ℕ)^h)
  | pair a b, x => Within h a x.1 ∧ Within h b x.2

theorem within_zero (h : ℕ) (k : Format) : Within h k k.zero := by
  induction k with
  | atom => exact Nat.pow_pos (by decide : 0 < (2:ℕ))
  | pair a b l r => exact ⟨l,r⟩

theorem scalar (k : Format) : Scalar Bit k.Data := by
  induction k with
  | atom => exact .index
  | pair a b l r => exact .pair l r

end Format

abbrev Entry (k : Format) := Bool × k.Data
abbrev Side (X : Type) (k : Format) := (ℕ × ℕ) × X → Run (Entry k)

structure Test (X Y : Type) where
  kind : Format
  count : ℕ → Run ℕ
  row : Side X kind
  point : Side Y kind

variable {X Y : Type} {k : Format}

def Agree (u v : Entry k) := u.1 = true ∧ v.1 = true ∧ u.2 = v.2

theorem Agree.swap {u v : Entry k} (h : Agree u v) : Agree v u :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

def Test.Hit (T : Test X Y) (h : ℕ) (x : X) (y : Y) :=
  ∃ i < (T.count h).1, Agree (T.row ((h,i),x)).1 (T.point ((h,i),y)).1

structure Bounded (a : Side X k) (count : ℕ → Run ℕ) (rate : ℕ → ℕ) : Prop where
  checked : Checked Bit a
  work : ∀ h i, i < (count h).1 → ∀ x,
    let z := a ((h,i),x)
    Format.Within h k z.1.2 ∧ z.2 ≤ rate h

structure Fast (T : Test X Y) (rate : ℕ → ℕ) : Prop where
  poly : Poly rate
  checked : Checked Bit T.count
  number : ∀ h, (T.count h).1 ≤ rate h ∧ (T.count h).2 ≤ rate h
  left : Bounded T.row T.count rate
  right : Bounded T.point T.count rate

def Test.Small (T : Test X Y) := ∃ rate, Fast T rate

def Test.flip (T : Test X Y) : Test Y X := ⟨T.kind,T.count,T.point,T.row⟩

theorem Test.hit_flip (T : Test X Y) (h : ℕ) (x : X) (y : Y) :
    T.flip.Hit h y x ↔ T.Hit h x y := by
  exact ⟨fun ⟨i,k,a⟩ => ⟨i,k,a.swap⟩,fun ⟨i,k,a⟩ => ⟨i,k,a.swap⟩⟩

theorem Test.Small.flip {T : Test X Y} (a : T.Small) : T.flip.Small := by
  obtain ⟨c,h⟩ := a
  exact ⟨c,h.poly,h.checked,h.number,h.right,h.left⟩

variable {V W : Type}

def Test.reindex (T : Test X Y) (f : V → X) (g : W → Y) : Test V W :=
  ⟨T.kind,T.count,fun z => T.row (z.1,f z.2), fun z => T.point (z.1,g z.2)⟩

theorem Test.hit_reindex (T : Test X Y) (f : V → X) (g : W → Y) (h : ℕ) (x : V) (y : W) :
    (T.reindex f g).Hit h x y ↔ T.Hit h (f x) (g y) := Iff.rfl

theorem Test.Small.reindex {T : Test X Y} (a : T.Small)
    {f : V → X} {g : W → Y} (u : Scalar Bit X) (v : Scalar Bit Y)
    (m : View Bit f) (n : View Bit g) : (T.reindex f g).Small := by
  obtain ⟨c,h⟩ := a
  refine ⟨c,h.poly,h.checked,h.number,
    ⟨Checked.input (p := fun z : (ℕ × ℕ) × V => (z.1,f z.2)) ?_ h.left.checked,
      fun d i hi x => h.left.work _ _ hi (f x)⟩,
    ⟨Checked.input (p := fun z : (ℕ × ℕ) × W => (z.1,g z.2)) ?_ h.right.checked,
      fun d i hi x => h.right.work _ _ hi (g x)⟩⟩
  · exact .split .arg (.take u m)
  · exact .split .arg (.take v n)

end GMP.Queries.Keys
