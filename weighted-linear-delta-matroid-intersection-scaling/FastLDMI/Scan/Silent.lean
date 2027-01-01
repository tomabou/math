import FastLDMI.Scan.Normal
import FastLDMI.Star.Upper

/-!
# A row test on the confirmed columns

The normal and every row killing the confirmed columns satisfy the
same triangular recurrences, including after any scalar extension.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Scan
open Star
variable {V K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {D : Data V K} {M : Model D} {s : State V K}
  {φ : K →+* F} {i j : V} {u v : V → F}

def lift (φ : K →+* F) (x : V → K) := fun i => φ (x i)

omit [DecidableEq V] in
theorem lift_dot (φ : K →+* F) (x y : V → K) :
    lift φ x ⬝ᵥ lift φ y = φ (x ⬝ᵥ y) := by
  simp [lift,dotProduct,map_sum,map_mul]

theorem lift_mul (φ : K →+* F) (A : Square V K) (x : V → K) :
    φ.mapMatrix A *ᵥ lift φ x = lift φ (A *ᵥ x) := funext fun i => lift_dot φ (A i) x

omit [Fintype V] in
@[simp] theorem lift_unit (φ : K →+* F) (i : V) :
    lift φ (unitVec K i) = unitVec F i := by ext; simp [lift,delta,apply_ite]

omit [Fintype V] in
theorem lift_col (φ : K →+* F) (i j : V) (a : K) :
    lift φ (col i j a) = col i j (φ a) := by
  unfold col
  change (fun k => φ (unitVec K i k - a * unitVec K j k)) = _
  simp only [map_sub,map_mul]
  change lift φ (unitVec K i) - φ a • lift φ (unitVec K j) = _
  rw [lift_unit,lift_unit]

namespace State

def Silent (s : State V K) (φ : K →+* F) (u : V → F) :=
  ∀ i, 0 < s.stamp i → u ⬝ᵥ lift φ (s.vector i) = 0

theorem Silent.rel (g : s.Silent φ u) (n : 0 < s.stamp i) :
    u i = φ (s.coeff i) * u (s.side i) := by
  have x := g i n
  rw [vector,lift_col,col,dotProduct_sub,dotProduct_smul,dot_unit,dot_unit,
      smul_eq_mul,sub_eq_zero] at x
  exact x

namespace Closed
variable (h : s.Closed M)
include h

theorem prop_at (z : s.Silent φ u) (full : s.mode i = .full) :
    u i = u (s.tag i) * φ (s.label D i) := by
  generalize time : s.last + 1 - s.stamp i = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases e : s.tag i = i
    · have b := h.valid.label_one full
      rw [e] at b
      rw [e,b,map_one,mul_one]
    have k := h.ready (Or.inr ⟨full,e⟩)
    have r := h.valid.local_col k
    have g := (has_tag r).1.trans full
    have p : u (s.side i) = u (s.tag i) * φ (s.label D (s.side i)) := by
      by_cases eq : s.tag (s.side i) = s.side i
      · have b := h.valid.label_one g
        rw [eq] at b
        rw [b,map_one,mul_one,← r,eq]
      have t := h.ready (Or.inr ⟨g,eq⟩)
      have l := (h.valid.later k).resolve_left (Nat.ne_of_gt t)
      have q := h.valid.book.bound (some (s.side i))
      rw [rank] at q
      rw [← r]
      exact ih _ (by omega) g rfl
    rw [z.rel k,p,h.valid.label_col k full,map_mul]
    ring

theorem silent_pin (z : s.Silent φ u) (pin : s.mode i = .pin) : u (D.hub i) = 0 := by
  have q := h.valid.facts.prop.fix i
  have g := (has_tag (h.valid.shape.star i)).1.trans pin
  have n := h.ready (Or.inl ⟨g,q⟩)
  have e := z _ n
  rw [(h.valid.pin_side n g).2,lift_unit,dot_unit] at e
  exact e

theorem proportional (z : s.Silent φ u) (full : s.mode i = .full) :
    h.valid.frame.cut i u = u (s.tag i) • h.valid.frame.cut i (lift φ (s.label D)) := by
  rw [← Frame.cut_smul]
  apply h.valid.frame.cut_eq.mpr
  intro j g
  change s.tag j = s.tag i at g
  rw [Pi.smul_apply,smul_eq_mul,← g]
  exact h.prop_at z ((has_tag g).1.trans full)

theorem incoming (z : s.Silent φ u) (off : ∀ i, s.mode i = .off → u i = 0) :
    h.valid.frame.In (lift φ (s.label D)) u :=
  ⟨off,fun _ => h.silent_pin z,fun i f => ⟨_,h.proportional z f⟩⟩

end Closed
end State
end FastLDMI.Scan
