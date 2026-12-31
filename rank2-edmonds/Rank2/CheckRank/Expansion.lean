import Rank2.Synth.Table
import Rank2.Certificate

/-! A finite syntax for a polynomial expansion in the pencil variables, with
coefficients in the term language of the input entries. The list may contain
the same exponent many times, including with cancelling coefficients. -/
set_option autoImplicit false
namespace Rank2.Synth.CheckRank
open MvPolynomial

variable {α : Type} {m : ℕ} {K : Type} [Field K]

def conj (l : List α) (p : α → Fml) : Fml :=
  l.foldr (fun a q => .and (p a) q) .yes

def disj (l : List α) (p : α → Fml) : Fml :=
  l.foldr (fun a q => .or (p a) q) .no

theorem holds_conj [DecidableEq K] (x : ℕ → K) (l : List α) (p : α → Fml) :
    (conj l p).holds x ↔ ∀ a ∈ l, (p a).holds x := by
  induction l with
  | nil => simp [conj]
  | cons a l ih => simp [conj] at ih ⊢; simp [ih]

theorem holds_disj [DecidableEq K] (x : ℕ → K) (l : List α) (p : α → Fml) :
    (disj l p).holds x ↔ ∃ a ∈ l, (p a).holds x := by
  induction l with
  | nil => simp [disj]
  | cons a l ih => simp [disj] at ih ⊢; rw [ih]

abbrev Exponent (m : ℕ) := Fin m → ℕ
abbrev Expansion (m : ℕ) := List (Exponent m × Tm)

def constant (t : Tm) : Expansion m := [(fun _ => 0, t)]

def variableX (i : Fin m) : Expansion m := [(fun j => if i = j then 1 else 0, .one)]

def shift (a : Exponent m × Tm) (p : Expansion m) : Expansion m :=
  p.map fun b => (fun i => a.1 i + b.1 i, .mul a.2 b.2)

def times (p q : Expansion m) : Expansion m :=
  p.flatMap fun a => shift a q

def sumFin : (n : ℕ) → (Fin n → Expansion m) → Expansion m
  | 0, _ => []
  | n+1, p => p 0 ++ sumFin n (fun i => p i.succ)

def coefficient (d : Exponent m) (p : Expansion m) : Tm :=
  p.foldr (fun a t => if a.1 = d then .add a.2 t else t) .zero

/-- Checking all coefficients represented in the original list suffices. -/
def vanishes (p : Expansion m) : Fml :=
  conj p (fun a => .eq (coefficient a.1 p) .zero)

noncomputable def deg (d : Exponent m) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm d

noncomputable def interpret (x : ℕ → K) : Expansion m → Pol m K
  | [] => 0
  | a :: p => monomial (deg a.1) (a.2.eval x) + interpret x p

theorem deg_apply (d : Exponent m) (i : Fin m) : deg d i = d i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply d) i

theorem deg_add (a b : Exponent m) :
    deg (fun i => a i + b i) = deg a + deg b := by
  ext i
  simp [deg_apply]

theorem deg_zero : deg (m := m) (fun _ => 0) = 0 := by
  ext i
  simp [deg_apply]

theorem deg_single (i : Fin m) :
    deg (fun j => if i = j then 1 else 0) = Finsupp.single i 1 := by
  ext j
  simp [deg_apply, Finsupp.single_apply]

theorem interpret_constant (x : ℕ → K) (t : Tm) :
    interpret (m := m) x (constant t) = C (t.eval x) := by
  simp only [constant, interpret, add_zero, deg_zero, C_apply]

theorem interpret_variable (x : ℕ → K) (i : Fin m) :
    interpret x (variableX i) = X i := by
  simp only [variableX, interpret, add_zero, deg_single, Tm.eval, X]

theorem interpret_add (x : ℕ → K) (p q : Expansion m) :
    interpret x (p ++ q) = interpret x p + interpret x q := by
  induction p with
  | nil => simp [interpret]
  | cons _ p ih => simp [interpret, ih, add_assoc]

theorem interpret_shift (x : ℕ → K) (a : Exponent m × Tm) (q : Expansion m) :
    interpret x (shift a q) =
      monomial (deg a.1) (a.2.eval x) * interpret x q := by
  induction q with
  | nil => simp [shift, interpret]
  | cons b q ih =>
    change interpret x ((fun i => a.1 i + b.1 i, .mul a.2 b.2) :: shift a q) = _
    rw [interpret, ih, interpret, mul_add, monomial_mul_monomial]
    simp only [Tm.eval, deg_add]

theorem interpret_times (x : ℕ → K) (p q : Expansion m) :
    interpret x (times p q) = interpret x p * interpret x q := by
  induction p with
  | nil => simp [times, interpret]
  | cons a p ih =>
    change interpret x (shift a q ++ times p q) = _
    rw [interpret_add, interpret_shift, ih, interpret, add_mul]

theorem interpret_sum (x : ℕ → K) (n : ℕ) (p : Fin n → Expansion m) :
    interpret x (sumFin n p) = ∑ i, interpret x (p i) := by
  induction n with
  | zero => simp [sumFin, interpret]
  | succ n ih =>
    rw [sumFin, interpret_add, Fin.sum_univ_succ, ih (fun i => p i.succ)]

theorem eval_coeff (x : ℕ → K) (d : Exponent m) (p : Expansion m) :
    (coefficient d p).eval x = (interpret x p).coeff (deg d) := by
  induction p with
  | nil => simp [coefficient, Tm.eval, interpret]
  | cons a p ih =>
    change Tm.eval x (if a.1 = d then .add a.2 (coefficient d p) else coefficient d p) = _
    rw [interpret, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
    have hd : deg a.1 = deg d ↔ a.1 = d := Finsupp.equivFunOnFinite.symm.injective.eq_iff
    by_cases ha : a.1 = d <;> simp [hd, ha, ih, Tm.eval]

theorem missing_coeff (d : Exponent m) (p : Expansion m)
    (h : ∀ a ∈ p, a.1 ≠ d) : coefficient d p = .zero := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (if a.1 = d then .add a.2 (coefficient d p) else coefficient d p) = _
    rw [ite_eq_right (h a (by simp)), ih fun b hb => h b (by simp [hb])]

theorem holds_vanishes [DecidableEq K] (x : ℕ → K) (p : Expansion m) :
    (vanishes p).holds x ↔ interpret x p = 0 := by
  simp only [vanishes, holds_conj, Fml.holds_eq, Tm.eval]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro d
    obtain ⟨d, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective d
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    change (interpret x p).coeff (deg d) = 0
    rw [← eval_coeff]
    by_cases hx : ∃ a ∈ p, a.1 = d
    · obtain ⟨a, ha, rfl⟩ := hx
      exact h a ha
    · push Not at hx
      rw [missing_coeff d p hx]
      rfl
  · intro h a _
    rw [eval_coeff, h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end Rank2.Synth.CheckRank
