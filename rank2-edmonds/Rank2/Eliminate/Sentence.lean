import Rank2.Eliminate.Seek
import Rank2.Eliminate.Simplify

/-! Eliminate a finite initial segment of the input stream. After
eliminating all used indices, the tail can be set to zero. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate

def depth : Tm → ℕ
  | .zero | .one => 0
  | .var i => i+1
  | .add u v | .mul u v => max (depth u) (depth v)
  | .neg u | .inv u => depth u

def arity : Fml → ℕ
  | .yes | .no => 0
  | .eq u v => max (depth u) (depth v)
  | .and f g | .or f g => max (arity f) (arity g)
  | .not f => arity f

def close : ℕ → Fml → Fml
  | 0, f => f
  | n+1, f => close n (Fold.trim (project (Fold.trim f)))

variable {K : Type} [Field K] {x y : ℕ → K}

theorem term_eq (t : Tm) (he : ∀ i < depth t, x i = y i) : t.eval x = t.eval y := by
  induction t with
  | var i => exact he i (Nat.lt_succ_self _)
  | zero | one => rfl
  | neg u ih | inv u ih => simp only [Tm.eval,ih he]
  | add u v hu hv | mul u v hu hv =>
    simp only [depth] at he
    simp only [Tm.eval,hu (fun i hi => he i (lt_of_lt_of_le hi (le_max_left ..))),
      hv (fun i hi => he i (lt_of_lt_of_le hi (le_max_right ..)))]

variable [DecidableEq K]

theorem formula_eq (p : Fml) (he : ∀ i < arity p, x i = y i) :
    p.holds x ↔ p.holds y := by
  induction p with
  | yes | no => rfl
  | eq u v =>
    simp only [arity] at he
    rw [Fml.holds_eq,Fml.holds_eq,term_eq u (fun i hi => he i (lt_of_lt_of_le hi (le_max_left ..))),
      term_eq v (fun i hi => he i (lt_of_lt_of_le hi (le_max_right ..)))]
  | not p hp => simp only [Fml.holds_not,hp he]
  | and p q hp hq | or p q hp hq =>
    simp only [arity] at he
    simp only [Fml.holds_and,Fml.holds_or,
      hp (fun i hi => he i (lt_of_lt_of_le hi (le_max_left ..))),
      hq (fun i hi => he i (lt_of_lt_of_le hi (le_max_right ..)))]

variable [IsAlgClosed K]

theorem close_iff (n : ℕ) (p : Fml) (x : ℕ → K) :
    (close n p).holds x ↔ ∃ y : ℕ → K, (∀ i, y (i+n) = x i) ∧ p.holds y := by
  induction n generalizing p with
  | zero =>
    rw [close]
    constructor
    · exact fun h => ⟨x,fun _ => rfl,h⟩
    rintro ⟨y,hy,hp⟩
    rwa [← show y = x from funext hy]
  | succ n ih =>
    rw [close,ih]
    simp only [Fold.trim_ok,project_iff]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨z,hz⟩ := h
      exact ⟨prepend z y,hy,hz⟩
    rintro ⟨y,hy,h⟩
    refine ⟨fun i => y (i+1),hy,⟨y 0,?_⟩⟩
    rwa [show prepend (y 0) (fun i => y (i+1)) = y by funext i;cases i <;> rfl]

theorem sentence (p : Fml) :
    (Fml.not (close (arity p) p.not)).holds (fun _ : ℕ => (0 : K)) ↔
      ∀ x : ℕ → K, p.holds x := by
  rw [Fml.holds_not,close_iff]
  constructor
  · intro h x
    by_contra hp
    let y := fun i => if i < arity p then x i else 0
    have hy : ∀ i < arity p, x i = y i := fun i hi => (ite_eq_left hi).symm
    exact h ⟨y,fun i => ite_eq_right (by omega),Fml.holds_not.mpr ((formula_eq p hy).not.mp hp)⟩
  · rintro h ⟨y,_,hb⟩
    exact Fml.holds_not.mp hb (h y)

end Rank2.Synth.Eliminate
