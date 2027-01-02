import NR15.Peak.Distance
import NR15.Ridge.Shelves
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strand

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Wedge NR15.Ridge Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n t d k H : ℕ} {root a : Fin n → Fin n}
  {h : Fin n → Pile F} {i j l m : Fin n} {L : Set (Fin n)}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {u : Fin n → Fin n → F} {p : Fin n → ℤ} {χ : Fin n → Bool}
  {c c' : Deck F n} {f : Set (Fin n) → ℕ} {P : Mouth.Scale}

theorem stands (r : Phys.Tree K root h l L u) (e : i ∈ L) (b : t ≤ (h i).2.1) :
    Ridge.head l (h i) i t ∈ L := by
  induction r generalizing t with
  | leaf a _ z =>
    have : t = 0 := Nat.eq_zero_of_le_zero (b.trans_eq (z i e))
    subst t; exact a
  | @node h l L u v d a y o g _ _ _ ih =>
    cases t with
    | zero => exact a
    | succ t =>
      rw [size_step g e] at b
      have w := Nat.le_of_succ_le_succ b
      rw [head_step (g.from_old i e) (g.head i e) w]
      exact o _ (y _ e) (ih _ (y _ e) rfl w)

theorem path (r : Phys.Tree K root h l L u) (e : i ∈ L) (e' : j ∈ L)
    (b : t ≤ (h i).2.1) (b' : t ≤ (h j).2.1)
    (s : Ridge.head l (h j) j t = Ridge.head l (h i) i t) (v : d ≤ t) :
    Ridge.head l (h j) j d = Ridge.head l (h i) i d := by
  induction r generalizing t d with
  | leaf a _ z =>
    have : d = 0 := Nat.eq_zero_of_le_zero (v.trans (b.trans_eq (z i e)))
    subst d; rfl
  | @node h l L u v₀ D a y o g w _ _ ih =>
    cases d with
    | zero => rfl
    | succ d =>
      cases t with
      | zero => omega
      | succ t =>
        rw [size_step g e] at b
        rw [size_step g e'] at b'
        have m := Nat.le_of_succ_le_succ b
        have m' := Nat.le_of_succ_le_succ b'
        rw [head_step (g.from_old i e) (g.head i e) m,
          head_step (g.from_old j e') (g.head j e') m'] at s
        have u₀ : D.pin j = D.pin i := by
          have q : D.pin (Ridge.head (D.pin j) (D.old j) j t) = D.pin j :=
            stands (w _ (y _ e')) rfl m'
          rw [s] at q
          exact q.symm.trans (stands (w _ (y _ e)) rfl m)
        rw [head_step (g.from_old i e) (g.head i e) (by omega),
          head_step (g.from_old j e') (g.head j e') (by omega),u₀]
        rw [u₀] at s
        exact ih _ (y _ e) rfl u₀ m m' s (by omega)


end NR15.Strand
