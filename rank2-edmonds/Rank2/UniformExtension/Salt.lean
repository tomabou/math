import Rank2.UniformExtension.Meter
import Mathlib.FieldTheory.Finite.Basic

/-! Uniform choice of the first two coefficients in odd characteristic.
The square table is filled once by a sequence of single writes. Searches
are two linear scans of the base field, not scans of candidate pairs. -/
set_option autoImplicit false
namespace Rank2.UniformExtension

variable {p : ℕ}

structure Salt (p : ℕ) where
  D : ZMod p
  a : ZMod p

def Salt.Valid (s : Salt p) :=
  (p = 2 ∧ s.D = 1) ∨
  (p ≠ 2 ∧ ¬IsSquare s.D ∧ ¬IsSquare (s.a ^ 2 - s.D))

namespace Salt

section Search
variable [NeZero p]

def marked (q : Vector Bool p) (x : ZMod p) : Bool := q[x.val]'(ZMod.val_lt x)

/-- Allocate a zeroed bit vector; position x² receives true. Modular
word operations are charged as a multiplication and a remainder. -/
def fill (p : ℕ) [NeZero p] : ℕ → Meter (Vector Bool p)
  | 0 => ⟨Vector.replicate p false, 4+4*p⟩
  | k+1 =>
    let s := fill p k
    let j := (k : ZMod p)*(k : ZMod p)
    ⟨s.val.set j.val true (ZMod.val_lt _), s.work + 20⟩

theorem filled (k : ℕ) (x : ZMod p) :
    marked (fill p k).val x = true ↔ ∃ j : ℕ, j < k ∧ x = (j : ZMod p)*j := by
  induction k with
  | zero => simp [fill,marked]
  | succ k ih =>
    rw [fill]
    dsimp only [marked]
    rw [Vector.getElem_set]
    by_cases he : ((k : ZMod p)*k).val = x.val
    · rw [ite_eq_left he]
      exact iff_of_true rfl ⟨k,by omega,by
        simpa using congrArg (Nat.cast : ℕ → ZMod p) he.symm⟩
    rw [ite_eq_right he]
    refine ih.trans ⟨?_,?_⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨j,by omega,hx⟩
    rintro ⟨j,hj,hx⟩
    have hn : j ≠ k := by rintro rfl; exact he (congrArg ZMod.val hx.symm)
    exact ⟨j,by omega,hx⟩

theorem squares (x : ZMod p) :
    marked (fill p p).val x = true ↔ IsSquare x := by
  rw [filled]
  refine ⟨?_,?_⟩
  · rintro ⟨j,_,hx⟩
    exact ⟨_,hx⟩
  rintro ⟨j,rfl⟩
  exact ⟨j.val,ZMod.val_lt j,by rw [ZMod.natCast_zmod_val]⟩

theorem fill_work (k : ℕ) : (fill p k).work = 4+4*p+20*k := by
  induction k with
  | zero => simp [fill]
  | succ k ih => simp only [fill,ih]; omega

/-- Return the last unmarked argument, with a zero default.
The counter charges the table read, branch and loop. -/
def hunt (q : Vector Bool p) (f : ZMod p → Meter (ZMod p)) : ℕ → Meter (ZMod p)
  | 0 => ⟨0,4⟩
  | k+1 =>
    let r := hunt q f k
    let b := f k
    ⟨if marked q b.val then r.val else (k : ZMod p),r.work+b.work+20⟩

theorem hunted (q : Vector Bool p) (f : ZMod p → Meter (ZMod p)) (k : ℕ)
    (h : ∃ j : ℕ, j < k ∧ marked q (f j).val ≠ true) :
    marked q (f (hunt q f k).val).val ≠ true := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    rw [hunt]
    dsimp only
    split
    · next hi =>
      obtain ⟨j,hj,hx⟩ := h
      have hn : j ≠ k := by rintro rfl; contradiction
      exact ih ⟨j,by omega,hx⟩
    · assumption

theorem finds (f : ZMod p → Meter (ZMod p))
    (h : ∃ x, ¬IsSquare (f x).val) :
    ¬IsSquare (f (hunt (fill p p).val f p).val).val := by
  rw [← squares]
  obtain ⟨x,hx⟩ := h
  apply hunted
  exact ⟨x.val,ZMod.val_lt x,by rw [ZMod.natCast_zmod_val]; exact fun he => hx ((squares _).mp he)⟩

theorem hunt_work (q : Vector Bool p) (f : ZMod p → Meter (ZMod p)) (k w : ℕ)
    (h : ∀ x, (f x).work = w) : (hunt q f k).work = 4+(w+20)*k := by
  induction k with
  | zero => simp [hunt]
  | succ k ih => simp only [hunt,ih,h]; ring

def direct (x : ZMod p) : Meter (ZMod p) := ⟨x,1⟩

def offset (d x : ZMod p) : Meter (ZMod p) := ⟨x*x-d,8⟩

def choose (p : ℕ) [NeZero p] : Meter (Salt p) :=
  if p = 2 then ⟨⟨1,0⟩,8⟩ else
    let q := fill p p
    let d := hunt q.val direct p
    let a := hunt q.val (offset d.val) p
    ⟨⟨d.val,a.val⟩,q.work+d.work+a.work+16⟩

theorem choose_work : (choose p).work ≤ 32+80*p := by
  unfold choose
  split
  · dsimp; omega
  dsimp only
  rw [fill_work,hunt_work _ direct _ 1 (fun _ => rfl),
    hunt_work _ (offset _) _ 8 (fun _ => rfl)]
  omega

end Search

variable [Fact p.Prime]

/-- If all x²-D were squares, subtraction by D would permute the
finite set of squares. Applying surjectivity to 0 gives a contradiction. -/
theorem shifted {D : ZMod p} (h : ¬IsSquare D) :
    ∃ x : ZMod p, ¬IsSquare (x^2-D) := by
  by_contra! hh
  let S := {a : ZMod p // IsSquare a}
  let f : S → S := fun a => ⟨a.val-D, by
    obtain ⟨t,ht⟩ := a.property
    rw [ht,←pow_two]
    exact hh t⟩
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hi ⟨0,IsSquare.zero⟩
  have hx : a.val = D := sub_eq_zero.mp (congrArg Subtype.val ha)
  exact h (hx ▸ a.property)

theorem chosen : (choose p).val.Valid := by
  unfold choose
  split
  · next h => exact .inl ⟨h,rfl⟩
  next h =>
  have hd := finds (direct (p:=p))
    (FiniteField.exists_nonsquare (by rw [ZMod.ringChar_zmod_n]; exact h))
  refine .inr ⟨h,hd,?_⟩
  have hs := shifted hd
  simp only [pow_two] at hs ⊢
  exact finds (offset _) hs

end Salt
end Rank2.UniformExtension
