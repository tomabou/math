import NR53.Buffered
import NR53.Earliest

/-! The leading nonzero scalar and the first independent coordinate.
The sentinel is the length of the column. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered
open Finset
variable {F : Type} [Field F] {r w a b x y i j : ℕ}

variable [DecidableEq F] {f g : Mem F}

def lead (r : ℕ) (f : Mem F) := leastTime r r fun i => if f i = 0 then r else i

theorem le_lead (i r : ℕ) (f : Mem F) :
    i ≤ lead r f ↔ i ≤ r ∧ ∀ t < i, f t = 0 := by
  rw [lead,least_iff]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u,fun t v => ?_⟩
    by_contra e
    simpa [e,v.not_ge] using h t (v.trans_le u)
  · rintro ⟨u,h⟩
    refine ⟨u,fun t _ => ?_⟩
    split
    · exact u
    · by_contra! e; exact ‹f t ≠ 0› (h _ e)

theorem lead_bound (r : ℕ) (f : Mem F) : lead r f ≤ r :=
  ((le_lead _ _ f).mp le_rfl).1

theorem before (lt : i < lead r f) : f i = 0 :=
  ((le_lead _ _ f).mp le_rfl).2 i lt

theorem lead_hit (u : lead r f < r) : f (lead r f) ≠ 0 := by
  intro eq
  apply Nat.not_succ_le_self (lead r f)
  exact (le_lead _ _ _).mpr ⟨u,fun t b => by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|v
    · exact eq
    · exact before v⟩

theorem lead_lt (u : i < r) (v : f i ≠ 0) : lead r f < r :=
  (le_of_not_gt (fun e => v (before e))).trans_lt u

theorem lead_miss (e : ¬ lead r f < r) {i : ℕ} (u : i < r) : f i = 0 :=
  before (u.trans_le (le_of_not_gt e))

def wedge (f g : Mem F) (x : ℕ) : Mem F :=
  fun i => f x * g i - f i * g x

def column (m : Panel F) (j : ℕ) : Mem F := fun i => atEntry m i j

omit [DecidableEq F] in
def Same (r : ℕ) (f g : Mem F) := ∃ z : F, z ≠ 0 ∧ ∀ i < r, f i = z * g i

omit [DecidableEq F] in
theorem Same.refl (r : ℕ) (f : Mem F) : Same r f f := ⟨1,one_ne_zero,by simp⟩

omit [DecidableEq F] in
theorem Same.symm (h : Same r f g) : Same r g f := by
  obtain ⟨z,e,p⟩ := h
  exact ⟨z⁻¹,inv_ne_zero e,fun i b => by rw [p _ b,inv_mul_cancel_left₀ e]⟩

omit [DecidableEq F] in
theorem Same.trans {k : Mem F} (h : Same r f g) (l : Same r g k) : Same r f k := by
  obtain ⟨z,e,p⟩ := h
  obtain ⟨u,v,q⟩ := l
  exact ⟨z*u,mul_ne_zero e v,fun i b => by rw [p _ b,q _ b,mul_assoc]⟩

omit [DecidableEq F] in
theorem Same.zero (h : Same r f g) (u : x < r) (v : y < r) : wedge f g x y = 0 := by
  obtain ⟨z,e,p⟩ := h
  rw [wedge,p _ u,p _ v];ring

theorem same_of_miss (v : lead r g < r) (e : f x ≠ 0)
    (miss : ¬lead r (wedge f g x) < r) : Same r f g := by
  have q (i) (h : i < r) : f x * g i = f i * g x :=
    sub_eq_zero.mp (lead_miss miss h)
  have b : g x ≠ 0 := by
    intro z
    have zz := q _ v
    rw [z,mul_zero] at zz
    exact mul_ne_zero e (lead_hit v) zz
  exact ⟨f x/g x,div_ne_zero e b,fun i h => by
    rw [div_mul_eq_mul_div,eq_div_iff b, q i h]⟩

end NR53.Buffered
