import GMP.Time.Search.Corners

/-!
# Adding and removing a hole

Cover is expressed by equality of nonnegative incidence counts.
A one on the parent side forces exactly one child, a zero forces
none. Identities remain valid for padded empty slots.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry

def bit (s : Store) (p : Shape) (e : ℕ) : ℕ := (punctured s p e).1.toNat

def away (s : Store) (z : ℕ) (a : Shape) := ∀ x, region s a x → ¬ owns s z x

def light (s : Store) (e f : ℕ) (a : Shape) :=
  (∀ x, region s a x → x < e ∨ f < x) ∨
  (∀ x, region s a x → x < f) ∨
  (∀ x, region s a x → e < x) ∨ ¬ Large s a

structure Piece (s : Store) (K H : ℕ) (p : Shape) (e f : ℕ) (a : Shape) : Prop where
  ok : Good s K a
  progress : height s H p < height s H a
  weight : light s e f a

variable {s : Store} {N K H u v w z e f x : ℕ} {p a b : Shape}

theorem bit_bound (s : Store) (p : Shape) (e : ℕ) : bit s p e ≤ 1 := Bool.toNat_le _

theorem bit_one : bit s p e = 1 ↔ region s p e := by
  have test := (punctured_spec s e p e le_rfl).1
  simpa [bit] using test

theorem bit_zero : bit s p e = 0 ↔ ¬ region s p e := by
  have := bit_bound s p e
  rw [← bit_one]
  omega

theorem bit_if [Decidable (region s p e)] :
    bit s p e = if region s p e then 1 else 0 := by
  split
  · exact bit_one.mpr ‹_›
  exact bit_zero.mpr ‹_›

theorem bit_null (s : Store) (u e : ℕ) : bit s (u,u) e = 0 :=
  bit_zero.mpr (null s u e)

theorem bit_sum (cover : ∀ x, region s p x ↔ region s a x ∨ region s b x)
    (disjoint : ∀ x, region s a x → ¬ region s b x) (x : ℕ) :
    bit s a x + bit s b x = bit s p x := by
  by_cases first : region s a x
  · rw [bit_one.mpr first,bit_zero.mpr (disjoint _ first),bit_one.mpr ((cover _).mpr (.inl first))]
  by_cases last : region s b x
  · rw [bit_zero.mpr first,bit_one.mpr last,bit_one.mpr ((cover _).mpr (.inr last))]
  have h : ¬ region s p x := by rw [cover]; exact not_or_intro first last
  rw [bit_zero.mpr first,bit_zero.mpr last,bit_zero.mpr h]

theorem away.light (h : away s z a) (l : owns s z e) (r : owns s z f) : Parcel.light s e f a := by
  refine .inl fun x hx => ?_
  by_contra! pair
  exact h x hx (GMP.Near.owns_between l r pair.1 pair.2)

variable (l : GMP.Near.Physical s N K H)
include l

theorem peel (uw : ancestor s u w) (wv : underneath s K w v) (x : ℕ) :
    bit s (u,w) x + bit s (w,v) x = bit s (u,v) x := by
  apply bit_sum
  · intro y
    have sub : owns s v y → owns s w y := by
      rcases wv with rfl|⟨_,a⟩
      · exact fun h => (owns_zero l.toLayout _ h).elim
      exact a.owns
    exact ⟨fun p => (or_iff_not_imp_left.mpr fun h =>
      ⟨of_not_not (fun no => h ⟨p.1,no⟩),p.2⟩),
      fun h => h.elim (fun top => ⟨top.1,fun ok => top.2 (sub ok)⟩)
        (fun inner => ⟨uw.owns inner.1,inner.2⟩)⟩
  exact fun _ a b => a.2 b.1

theorem outer_piece (g : Good s K p) (hw : Valid K w) (up : ancestor s p.1 w)
    (below : underneath s K w p.2) (x : region s p e) (y : owns s w e) (r : owns s w f) :
    Piece s K H p e f (p.1,w) := by
  have ne : w ≠ p.2 := fun eq => x.2 (eq ▸ y)
  have clear : away s w (p.1,w) := fun _ h => h.2
  exact ⟨⟨g.top,.inr ⟨hw,up⟩⟩,widens l below hw ne _,clear.light y r⟩

theorem zero_piece (g : Good s K p) (hi : Valid K w) (up : ancestor s p.1 w)
    (below : underneath s K w p.2) (x : region s p e) (y : owns s w e) (f : ℕ) :
    Piece s K H p e f (w,w) := by
  refine ⟨⟨hi,.inr ⟨hi,ancestor.refl _ _⟩⟩,?_,.inl fun t h => (null _ _ _ h).elim⟩
  by_cases eq : p.1 = w
  · have ne : w ≠ p.2 := fun e => x.2 (e ▸ y)
    exact (show height s H p = height s H (w,p.2) by simp [← eq]).trans_lt (widens l below hi ne _)
  exact descends l g ⟨hi,.inr ⟨hi,ancestor.refl _ _⟩⟩ up eq

end GMP.Search.Parcel

