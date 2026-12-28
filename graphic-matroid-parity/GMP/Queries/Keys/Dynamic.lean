import GMP.Queries.Keys.Sweep

/-!
# The comparison index theorem

A uniform implementation for every test with small tag count.
The initial, update and lookup bounds share one polynomial.
-/

namespace GMP.Queries.Keys.Index

open GMP.Cost GMP.Structures GMP.Structures.Mutations

variable {X Y : Type} {T : Test X Y} {k : Format} {rate : ℕ → ℕ}

def tariff (k : Format) (rate : ℕ → ℕ) (h : ℕ) :=
  35 + 18*rate h + rateChange k rate h + rateQuery k rate h

theorem tariff_poly (r : Poly rate) (k : Format) : Poly (tariff k rate) :=
  (((Poly.const 35).add ((Poly.const 18).mul r)).add (change_poly r k)).add (query_poly r k)

structure Works (T : Test X Y) (cost : ℕ → ℕ) : Prop where
  poly : Poly cost
  checkedBuild : Checked Bit (build T)
  checkedChange : Checked Bit (change T)
  checkedQuery : Checked Bit (query T)
  initial : ∀ M h, Stored T M h (build T (M,h)).1 0 ∧ (build T (M,h)).2 ≤ (M+1)*cost h
  mutate : ∀ M h, Supports (change T) (Legal M) (Stored T M h) (cost h)
  answer : ∀ {M h s rows}, Stored T M h s rows → Legal M rows → ∀ y,
    let z := query T (s,y)
    z.1.1 = s ∧ Answered T h rows y z.1.2 ∧ z.2 ≤ cost h

theorem works (u : Scalar Bit X) (v : Scalar Bit Y) (f : Fast T rate) :
    Works T (tariff T.kind rate) := by
  refine ⟨tariff_poly f.poly _,build_checked f,change_checked u f,query_checked f v,?_,?_,?_⟩
  · intro M h
    have b := build_spec f M h
    exact ⟨b.1,b.2.trans (Nat.mul_le_mul_left _ (by unfold tariff; omega))⟩
  · intro M h
    have b := change_spec f M h
    refine ⟨b.smaller,?_⟩
    intro s x y c a l r e
    have z := b.change a l r e
    exact ⟨z.1,z.2.trans (by unfold tariff; omega)⟩
  · intro M h s rows a b y
    have z := a.query f b y
    exact ⟨z.1,z.2.1,z.2.2.trans (by unfold tariff; omega)⟩

theorem dynamic (x : Scalar Bit X) (y : Scalar Bit Y) (v : T.Small) :
    ∃ cost, Works T cost := by
  obtain ⟨_,p⟩ := v
  exact ⟨_,works x y p⟩

end GMP.Queries.Keys.Index
