import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Std

section
/-!
# Slope order for truncated external displacements

A position is a coefficient of `t^b z^a`, with `0 ≤ b < P` and `1 ≤ a ≤ d`.
The order of a position is the decreasing rational slope `(P-b)/a`, breaking
ties by increasing `a`.  No arithmetic on fractions is needed.

The last theorem proves total correctness of the finite reconstruction
schedule from a local inversion theorem.  The local theorem only needs
correctness of earlier positions, plus arbitrary coordinatewise conditions.
-/

namespace WSlope

abbrev Pos (P d : Nat) := Fin P × Fin d

variable {P d : Nat}

def ord (i : Pos P d) : Nat := i.1.val

def deg (i : Pos P d) : Nat := i.2.val + 1

def gap (i : Pos P d) : Nat := P - ord i

theorem ord_lt (i : Pos P d) : ord i < P := i.1.isLt

theorem deg_pos (i : Pos P d) : 0 < deg i := Nat.succ_pos _

theorem gap_pos (i : Pos P d) : 0 < gap i := Nat.sub_pos_of_lt (ord_lt i)

/-- Exponent after `t = T^(deg i)`, `z = T^(gap i) A`. -/
def weight (i j : Pos P d) := ord j * deg i + gap i * deg j

def threshold (i : Pos P d) := P * deg i

/-- Strict processing order, earlier positions first. -/
def Earlier (j i : Pos P d) : Prop :=
  gap i * deg j < gap j * deg i ∨
    (gap i * deg j = gap j * deg i ∧ deg j < deg i)

theorem weight_balance (i j : Pos P d) :
    weight i j + gap j * deg i = threshold i + gap i * deg j := by
  have hj : ord j + gap j = P := Nat.add_sub_of_le (Nat.le_of_lt (ord_lt j))
  unfold weight threshold
  rw [Nat.add_right_comm, ← Nat.add_mul, hj]

@[simp] theorem weight_self (i : Pos P d) : weight i i = threshold i := by
  have h := weight_balance i i
  omega

theorem earlier_iff_weight (i j : Pos P d) :
    Earlier j i ↔ weight i j < threshold i ∨
      (weight i j = threshold i ∧ deg j < deg i) := by
  have h := weight_balance i j
  unfold Earlier
  omega

/-- A non-strict comparator for the executable merge sort. -/
def Ahead (i j : Pos P d) : Prop :=
  gap j * deg i < gap i * deg j ∨
    (gap j * deg i = gap i * deg j ∧ deg i ≤ deg j)

instance (i j : Pos P d) : Decidable (Ahead i j) := by
  unfold Ahead
  infer_instance

theorem ahead_iff (i j : Pos P d) : Ahead i j ↔ ¬ Earlier j i := by
  unfold Ahead Earlier
  omega

theorem ahead_total (i j : Pos P d) : Ahead i j ∨ Ahead j i := by
  unfold Ahead
  omega

theorem ahead_trans (i j k : Pos P d) (hij : Ahead i j) (hjk : Ahead j k) :
    Ahead i k := by
  unfold Ahead at *
  have h₁ : gap j * deg i ≤ gap i * deg j := by omega
  have h₂ : gap k * deg j ≤ gap j * deg k := by omega
  have a := Nat.mul_le_mul_right (deg k) h₁
  have b := Nat.mul_le_mul_right (deg i) h₂
  rw [Nat.mul_right_comm (gap i)] at a
  rw [Nat.mul_right_comm (gap k), Nat.mul_right_comm (gap j)] at b
  have h := Nat.le_of_mul_le_mul_right (Nat.le_trans b a) (deg_pos j)
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · exact Or.inl hlt
  right
  refine ⟨heq, ?_⟩
  rw [heq] at b
  have ha := Nat.le_antisymm a b
  rw [Nat.mul_right_comm (gap i)] at ha
  have hb := Nat.eq_of_mul_eq_mul_right (deg_pos k) ha
  have hc : gap k * deg j = gap j * deg k := by
    apply Nat.eq_of_mul_eq_mul_right (deg_pos i)
    rw [Nat.mul_right_comm (gap k), Nat.mul_right_comm (gap j), heq]
    exact Nat.le_antisymm b a
  omega

def cmp (i j : Pos P d) : Bool := decide (Ahead i j)

def grid (P d : Nat) : List (Pos P d) :=
  (List.finRange P).flatMap fun b => (List.finRange d).map fun a => (b, a)

def schedule (P d : Nat) := (grid P d).mergeSort cmp

theorem mem_grid (i : Pos P d) : i ∈ grid P d := by
  exact List.mem_flatMap.mpr
    ⟨i.1, List.mem_finRange _, List.mem_map.mpr ⟨i.2, List.mem_finRange _, rfl⟩⟩

theorem mem_schedule (i : Pos P d) : i ∈ schedule P d :=
  List.mem_mergeSort.mpr (mem_grid i)

theorem schedule_sorted (P d : Nat) :
    (schedule P d).Pairwise (fun i j => ¬ Earlier j i) := by
  have hw : ∀ (i j k : Pos P d), cmp i j = true → cmp j k = true → cmp i k = true := by
    intro i j k
    simp only [cmp, decide_eq_true_eq]
    exact ahead_trans i j k
  have ht : ∀ (i j : Pos P d), (cmp i j || cmp j i) = true := by
    intro i j
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact ahead_total i j
  apply List.Pairwise.imp _ (List.pairwise_mergeSort hw ht (grid P d))
  intro i j hij
  exact (ahead_iff i j).mp (of_decide_eq_true hij)

/-- Each position stores a vector of coefficients, here an arbitrary type `V`. -/
abbrev Table (P d : Nat) (V : Type) := Pos P d → V

variable {V : Type}

def overwrite (B : Table P d V) (i : Pos P d) (v : V) : Table P d V :=
  fun j => if j = i then v else B j

def run (decode : Table P d V → Pos P d → V) (B : Table P d V) : Table P d V :=
  (schedule P d).foldl (fun T i => overwrite T i (decode T i)) B

/-- Known entries, e.g. the prescribed proper rows, may be fixed separately at
each position. The local rule has access only to the current candidate table. -/
theorem run_eq (X : Table P d V) (allow : Pos P d → V → Prop)
    (decode : Table P d V → Pos P d → V)
    (hx : ∀ i, allow i (X i))
    (step : ∀ (B : Table P d V) (i : Pos P d), (∀ j, allow j (B j)) →
       (∀ j, Earlier j i → B j = X j) → decode B i = X i)
    (B : Table P d V) (hb : ∀ i, allow i (B i)) : run decode B = X := by
  suffices loop : ∀ (l : List (Pos P d)) (T : Table P d V),
      l.Pairwise (fun i j => ¬ Earlier j i) →
      (∀ j, allow j (T j)) → (∀ j, j ∉ l → T j = X j) →
      l.foldl (fun U i => overwrite U i (decode U i)) T = X by
    exact loop (schedule P d) B (schedule_sorted P d) hb
      (fun j h => False.elim (h (mem_schedule j)))
  intro l
  induction l with
  | nil =>
      intro T _ _ h
      exact funext fun j => h j (by simp)
  | cons i l ih =>
      intro T hs ht hknown
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
      have hdecode : decode T i = X i := by
        apply step T i ht
        intro j hj
        apply hknown
        intro hmem
        rcases List.mem_cons.mp hmem with hji | hji
        · subst j
          unfold Earlier at hj
          omega
        · exact hhead j hji hj
      rw [List.foldl_cons, hdecode]
      apply ih _ htail
      · intro j
        by_cases hji : j = i
        · subst j
          simpa [overwrite] using hx i
        · simpa [overwrite, hji] using ht j
      · intro j hj
        by_cases hji : j = i
        · subst j
          simp [overwrite]
        · have he := hknown j (by simp [hji, hj])
          simpa [overwrite, hji] using he

end WSlope

end

section
/-!
# Decoding an admissible coefficient vector

The observed coordinates are prescribed entries of every candidate.  The
only differences that can occur lie in the complementary coordinate space.
The solver receives a system and its right-hand side.  It does not receive
the true table.  Any left inverse on the allowed coordinates suffices.
-/

namespace WSlope

variable {P d : Nat} {σ K G W : Type} [AddCommGroup K]

def Supported (known : σ → Prop) (v : σ → K) : Prop :=
  ∀ x, known x → v x = 0

def Agrees (known : σ → Prop) (B X : Table P d (σ → K)) : Prop :=
  ∀ i x, known x → B i x = X i x

def delta (B X : Table P d (σ → K)) (i : Pos P d) (x : σ) : K :=
  B i x - X i x

theorem delta_supported {known : σ → Prop} {B X : Table P d (σ → K)}
    (h : Agrees known B X) (i : Pos P d) : Supported known (delta B X i) := by
  intro x hx
  unfold delta
  rw [h i x hx, sub_self]

/-- The first observed component specifies the coefficient system. The
second component is its measured right-hand side. -/
def corrected (read : Table P d (σ → K) → Pos P d → G × W)
    (solve : G → W → σ → K) (B : Table P d (σ → K)) (i : Pos P d) (x : σ) :=
  B i x - solve (read B i).1 (read B i).2 x

/-- Total correctness for every solver that inverts the actual system on
supported inputs.  It may behave arbitrarily on inconsistent systems. -/
theorem reconstruct_of_leftInverse
    (X : Table P d (σ → K)) (known : σ → Prop)
    (L : G → (σ → K) → W) (g : G)
    (read : Table P d (σ → K) → Pos P d → G × W)
    (solve : G → W → σ → K)
    (hs : ∀ v, Supported known v → solve g (L g v) = v)
    (hread : ∀ (B : Table P d (σ → K)) (i : Pos P d), Agrees known B X →
      (∀ j, Earlier j i → B j = X j) → read B i = (g, L g (delta B X i)))
    (initial : Table P d (σ → K)) (hinit : Agrees known initial X) :
    run (corrected read solve) initial = X := by
  apply run_eq X (fun i row => ∀ x, known x → row x = X i x) _
      (fun _ _ _ => rfl) _ initial hinit
  intro B i hb he
  have h := hread B i hb he
  funext x
  unfold corrected
  rw [h]
  change B i x - solve g (L g (delta B X i)) x = X i x
  rw [hs _ (delta_supported hb i)]
  exact sub_sub_cancel (B i x) (X i x)

end WSlope

end

section
/-!
# Coefficients on the current slope line

The dilated monomials have integral exponents `weight i j`.  A pair of
exponents (power of the dilating variable, power of the external variable)
identifies at most one original position. This gives a direct executable
description of the line residue, without any formal division.
-/

namespace WSlope

variable {P d : Nat} {σ K : Type}

theorem same_weight_degree (i j k : Pos P d) (hw : weight i j = weight i k)
    (ha : deg j = deg k) : j = k := by
  unfold weight at hw
  rw [ha] at hw
  have ht : ord j * deg i = ord k * deg i := by omega
  apply Prod.ext
  · exact Fin.ext (Nat.eq_of_mul_eq_mul_right (deg_pos i) ht)
  · apply Fin.ext
    unfold deg at ha
    omega

def atBidegree (i : Pos P d) (r n : Nat) :=
  (grid P d).find? fun j => decide (weight i j = r ∧ deg j = n)

theorem atBidegree_some (i j : Pos P d) (r n : Nat) :
    atBidegree i r n = some j ↔ weight i j = r ∧ deg j = n := by
  constructor
  · intro h
    unfold atBidegree at h
    have hh := List.find?_some h
    exact of_decide_eq_true hh
  · rintro ⟨hw, hd⟩
    cases h : atBidegree i r n with
    | none =>
        exact False.elim ((List.find?_eq_none.mp h j (mem_grid j))
          (decide_eq_true ⟨hw, hd⟩))
    | some k =>
        unfold atBidegree at h
        have hh := List.find?_some h
        have hk : weight i k = r ∧ deg k = n := of_decide_eq_true hh
        rw [same_weight_degree i k j (hk.1.trans hw.symm) (hk.2.trans hd.symm)]

variable [AddCommGroup K]

/-- The coefficient of `T^r A^n` in the difference of dilated tables.
The common external constant slice cancels. -/
def dilated (i : Pos P d) (B X : Table P d (σ → K)) (r n : Nat) (x : σ) : K :=
  match atBidegree i r n with
  | none => 0
  | some j => delta B X j x

/-- The coefficient of `A^n` after removing the threshold power of `T`
and reducing modulo `T`. -/
def residue (i : Pos P d) (B X : Table P d (σ → K)) (n : Nat) (x : σ) : K :=
  dilated i B X (threshold i) n x

theorem dilated_eq (i j : Pos P d) (B X : Table P d (σ → K)) (x : σ) :
    dilated i B X (weight i j) (deg j) x = delta B X j x := by
  unfold dilated
  rw [(atBidegree_some i j _ _).mpr ⟨rfl,rfl⟩]

theorem residue_below (i : Pos P d) (B X : Table P d (σ → K))
    (he : ∀ j, Earlier j i → B j = X j) {n : Nat} (hn : n < deg i)
    (x : σ) : residue i B X n x = 0 := by
  unfold residue dilated
  cases h : atBidegree i (threshold i) n with
  | none => rfl
  | some j =>
      have hh := (atBidegree_some i j _ n).mp h
      have hj := he j ((earlier_iff_weight i j).mpr (.inr ⟨hh.1, hh.2 ▸ hn⟩))
      change B j x - X j x = 0
      rw [hj, sub_self]

theorem residue_at (i : Pos P d) (B X : Table P d (σ → K)) (x : σ) :
    residue i B X (deg i) x = B i x - X i x := by
  simpa only [residue, weight_self, delta] using dilated_eq i i B X x

end WSlope

end

section
/-!
# First occupied coefficient and Cauchy products

These identities apply to any characteristic.  In particular, the coefficient
at a positive order `n` at which a variation starts obeys the ordinary product
rule, even if `n` vanishes as a scalar.
-/

namespace WSlope

variable {P d : Nat} {σ K R : Type}

theorem bidegree_sum [AddCommGroup K] [AddCommMonoid R] (ι : K → R)
    (h0 : ι 0 = 0) (i : Pos P d) (B H : Table P d (σ → K)) (r n : Nat) (x : σ) :
    (∑ j : Pos P d, if weight i j = r ∧ deg j = n then ι (delta B H j x) else 0)
        = ι (dilated i B H r n x) := by
  unfold dilated
  cases h : atBidegree i r n with
  | none =>
      rw [h0]
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg fun hj => by
        have e := (atBidegree_some i j r n).mpr hj
        rw [h] at e
        contradiction
  | some j =>
      rw [Finset.sum_eq_single j]
      · exact if_pos ((atBidegree_some i j r n).mp h)
      · intro k _ hne
        exact if_neg fun hk => hne (Option.some.inj
          (((atBidegree_some i k r n).mpr hk).symm.trans h))
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))

/-- `FirstJet n p y v` records the coefficients through degree `n` of
`p = y + A^n v + higher terms`. -/
structure FirstJet [Zero R] (n : Nat) (p : Nat → R) (y v : R) : Prop where
  constant : p 0 = y
  lower : ∀ k, 0 < k → k < n → p k = 0
  leading : p n = v

def conv [Semiring R] (p q : Nat → R) (n : Nat) : R :=
  ∑ k ∈ Finset.range (n+1), p k * q (n-k)

namespace FirstJet

variable [Semiring R] {n : Nat} {p q : Nat → R} {a b u v : R}

theorem add (hp : FirstJet n p a u) (hq : FirstJet n q b v) :
    FirstJet n (fun k => p k + q k) (a+b) (u+v) := by
  constructor
  · exact congrArg₂ (· + ·) hp.constant hq.constant
  · intro k hk hkn
    rw [hp.lower k hk hkn, hq.lower k hk hkn, zero_add]
  · exact congrArg₂ (· + ·) hp.leading hq.leading

theorem mul (hp : FirstJet n p a u) (hq : FirstJet n q b v) (hn : 0 < n) :
    FirstJet n (conv p q) (a*b) (a*v + u*b) := by
  constructor
  · simp [conv, hp.constant, hq.constant]
  · intro k hk hkn
    apply Finset.sum_eq_zero
    intro j hj
    have hle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    by_cases h : j = 0
    · subst j
      rw [Nat.sub_zero, hq.lower k hk hkn, mul_zero]
    · rw [hp.lower j (by omega) (by omega), zero_mul]
  · unfold conv
    rw [Finset.sum_range_succ]
    have hsum : (∑ k ∈ Finset.range n, p k * q (n-k)) = a * v := by
      rw [Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, hp.constant, hq.leading]
      · intro k hk hne
        rw [hp.lower k (by omega) (Finset.mem_range.mp hk), zero_mul]
      · exact fun h => False.elim (h (Finset.mem_range.mpr hn))
    rw [hsum, Nat.sub_self, hp.leading, hq.constant]

theorem const (hn : 0 < n) (r : R) :
    FirstJet n (fun k => if k = 0 then r else 0) r 0 := by
  constructor
  · exact if_pos rfl
  · intro k hk _
    exact if_neg (Nat.ne_of_gt hk)
  · exact if_neg (Nat.ne_of_gt hn)

end FirstJet

/-- Substitution of a line residue in a noise coordinate starts in exactly
the current degree, with coefficient equal to the error being corrected. -/
theorem noise_jet [AddCommGroup K] [Semiring R] (ι : K → R) (h0 : ι 0 = 0)
    (U : σ → R) (i : Pos P d) (B H : Table P d (σ → K))
    (he : ∀ j, Earlier j i → B j = H j) (x : σ) :
    FirstJet (deg i) (fun k => (if k = 0 then U x else 0) + ι (residue i B H k x))
      (U x) (ι (delta B H i x)) := by
  constructor
  · simp [residue_below i B H he (deg_pos i), h0]
  · intro k hk hkn
    simp [Nat.ne_of_gt hk, residue_below i B H he hkn, h0]
  · simp [Nat.ne_of_gt (deg_pos i), residue_at, delta]

end WSlope

end

/-!
# Polynomial response and the linear system on the missing rows

The noise coordinates are independent variables, including over finite
fields. The index of a test may include the monomial in the internal
translation variables. Those variables have thus already been expanded.

The response is extracted from genuine polynomial substitution, not from
evaluation on field-valued noise samples. A coefficientwise matrix formula
and a restricted injectivity criterion are proved below.
-/

noncomputable section

namespace WSlope

open Polynomial

abbrev Test (σ K : Type) [CommRing K] := MvPolynomial σ K
abbrev Curve (σ K : Type) [CommRing K] := Polynomial (Test σ K)
abbrev Plane (σ K : Type) [CommRing K] := Polynomial (Curve σ K)

variable {σ K ι : Type} [CommRing K]

/-- Replace every noise variable by the specified curve in the external
parameter. -/
def along (y : σ → Curve σ K) : Test σ K →+* Curve σ K :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) y

@[simp] theorem along_C (y : σ → Curve σ K) (r : K) :
    along y (MvPolynomial.C r) = C (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem along_X (y : σ → Curve σ K) (i : σ) :
    along y (MvPolynomial.X i) = y i :=
  MvPolynomial.eval₂Hom_X' _ _ _

def affine (v : σ → K) (x : σ) : Curve σ K :=
  C (MvPolynomial.X x) + C (MvPolynomial.C (v x)) * X

/-- Coefficient of `A` in `g(U+A v)`, i.e. the ordinary directional
derivative with no factorial divisions. -/
def tangent (g : Test σ K) (v : σ → K) : Test σ K :=
  (along (affine v) g).coeff 1

theorem affine_constant (g : Test σ K) (v : σ → K) :
    (along (affine v) g).coeff 0 = g := by
  induction g using MvPolynomial.induction_on with
  | C r => rw [along_C, coeff_C_zero]
  | add f g hf hg => rw [map_add, coeff_add, hf, hg]
  | mul_X g x hg =>
      rw [map_mul, along_X, mul_coeff_zero, hg]
      simp [affine]

@[simp] theorem tangent_C (r : K) (v : σ → K) :
    tangent (MvPolynomial.C r) v = 0 := by
  simp [tangent]

theorem tangent_add (f g : Test σ K) (v : σ → K) :
    tangent (f+g) v = tangent f v + tangent g v := by
  unfold tangent
  rw [map_add, coeff_add]

theorem tangent_mul (f g : Test σ K) (v : σ → K) :
    tangent (f*g) v = f * tangent g v + tangent f v * g := by
  unfold tangent
  rw [map_mul, mul_coeff_one, affine_constant, affine_constant]

@[simp] theorem tangent_X (x : σ) (v : σ → K) :
    tangent (MvPolynomial.X x) v = MvPolynomial.C (v x) := by
  unfold tangent
  rw [along_X, affine, coeff_add, coeff_C_mul_X, coeff_C]
  simp

theorem polynomial_conv {R : Type} [CommRing R] (p q : Polynomial R) :
    (p*q).coeff = conv p.coeff q.coeff := by
  funext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- The triangular rule. Knowing the first nonconstant coefficient of
each input curve suffices for the output coefficient at the same order. -/
theorem along_jet (g : Test σ K) (v : σ → K) (y : σ → Curve σ K)
    {n : Nat} (hn : 0 < n)
    (hy : ∀ x, FirstJet n (y x).coeff (MvPolynomial.X x) (MvPolynomial.C (v x))) :
    FirstJet n (along y g).coeff g (tangent g v) := by
  induction g using MvPolynomial.induction_on with
  | C r =>
      rw [along_C, tangent_C]
      have hc : (C (MvPolynomial.C r) : Curve σ K).coeff =
          (fun k => if k = 0 then MvPolynomial.C r else 0) := by
        funext k
        exact coeff_C
      rw [hc]
      exact FirstJet.const hn _
  | add f g hf hg =>
      rw [map_add, tangent_add]
      have hs : (along y f + along y g).coeff =
          (fun k => (along y f).coeff k + (along y g).coeff k) := by
        funext k
        exact coeff_add _ _ _
      rw [hs]
      exact hf.add hg
  | mul_X f x hf =>
      rw [map_mul, along_X, polynomial_conv, tangent_mul, tangent_X]
      exact hf.mul (hy x) hn

/-- The equations obtained across the whole test family. -/
def response (g : ι → Test σ K) (v : σ → K) (a : ι) := tangent (g a) v

def Good (known : σ → Prop) (g : ι → Test σ K) : Prop :=
  ∀ v, Supported known v → (∀ a, tangent (g a) v = 0) → ∀ x, v x = 0

section Coefficients

variable [Fintype σ] [DecidableEq σ]

def unitVec (K : Type) [CommRing K] (i x : σ) : K :=
  if i = x then 1 else 0

/-- Expansion of the derivative into the actual coordinate columns. -/
theorem tangent_columns (g : Test σ K) (v : σ → K) :
    tangent g v = ∑ x, MvPolynomial.C (v x) * tangent g (unitVec K x) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
      rw [tangent_add, hf, hg]
      simp only [tangent_add, mul_add, Finset.sum_add_distrib]
  | mul_X f x hf =>
      rw [tangent_mul, tangent_X, hf]
      simp only [tangent_mul, tangent_X, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp [unitVec, apply_ite MvPolynomial.C]
        exact mul_comm _ _
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

def entry (g : ι → Test σ K) (a : ι) (m : σ →₀ Nat) (x : σ) : K :=
  MvPolynomial.coeff m (tangent (g a) (unitVec K x))

theorem response_coeff (g : ι → Test σ K) (a : ι)
    (m : σ →₀ Nat) (v : σ → K) :
    MvPolynomial.coeff m (response g v a) = ∑ x, v x * entry g a m x := by
  unfold response entry
  rw [tangent_columns, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul]

end Coefficients

end WSlope

end

/-!
# A polynomial proof of the weighted substitution identity

`Plane σ K` is K[U][A][T], with arithmetic in the univariate polynomial
rings performed by Mathlib.  Before dilation the names of the outer and
inner variables are t and z.  At cell i, substitute t = T^(deg i) and
z = A T^(gap i).  This clears all denominators of the rational slope.
-/

noncomputable section

namespace WSlope

open Polynomial

variable {P d : Nat} {σ K : Type} [CommRing K]

abbrev Slice (P : Nat) (σ K : Type) := Fin P → σ → K

def scalar : K →+* Plane σ K :=
  Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C)

def noise (x : σ) : Plane σ K := C (C (MvPolynomial.X x))
def externalVar : Plane σ K := C X

/-- The polynomial vector encoded by the stored constant slice and the
positive external coefficients of the table. -/
def body (t z : Plane σ K) (slice : Slice P σ K) (B : Table P d (σ → K))
    (x : σ) : Plane σ K :=
  (∑ b, scalar (slice b x) * t ^ b.val) +
    ∑ j, scalar (B j x) * (t ^ ord j * z ^ deg j)

/-- The raw test at a specified table and outer and external variables. -/
def atTable (t z : Plane σ K) (slice : Slice P σ K) (B : Table P d (σ → K))
    (f : Test σ K) : Plane σ K :=
  MvPolynomial.eval₂Hom scalar (fun x => body t z slice B x + t ^ P * noise x) f

def tiltedT (i : Pos P d) : Plane σ K := X ^ deg i
def tiltedZ (i : Pos P d) : Plane σ K := externalVar * X ^ gap i

theorem tilted_precision (i : Pos P d) :
    (tiltedT i : Plane σ K) ^ P = X ^ threshold i := by
  unfold tiltedT threshold
  rw [← pow_mul, Nat.mul_comm]

theorem tilted_monomial (i j : Pos P d) :
    (tiltedT i : Plane σ K) ^ ord j * tiltedZ i ^ deg j =
      externalVar ^ deg j * X ^ weight i j := by
  unfold tiltedT tiltedZ weight
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (deg i) (ord j), pow_add]
  ring

/-- One term in the quotient by `T^(threshold i)`. -/
def shiftedTerm (i j : Pos P d) (r : K) : Plane σ K :=
  if threshold i ≤ weight i j then
    C (C (MvPolynomial.C r) * X ^ deg j) * X ^ (weight i j - threshold i)
  else 0

def shift (i : Pos P d) (B H : Table P d (σ → K)) (x : σ) : Plane σ K :=
  ∑ j, shiftedTerm i j (delta B H j x)

theorem shift_coeff (i : Pos P d) (B H : Table P d (σ → K)) (x : σ) (n : Nat) :
    ((shift i B H x).coeff 0).coeff n = MvPolynomial.C (residue i B H n x) := by
  unfold residue shift
  rw [← bidegree_sum (MvPolynomial.C (σ := σ)) (map_zero _),
      finset_sum_coeff, finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  unfold shiftedTerm
  by_cases h : threshold i ≤ weight i j
  · rw [if_pos h, coeff_C_mul_X_pow]
    by_cases he : weight i j = threshold i
    · simp [he, eq_comm]
    · have hn : 0 ≠ weight i j - threshold i := by omega
      simp [hn, he]
  · have hn : weight i j ≠ threshold i := by omega
    simp [h, hn]

theorem term_difference (i j : Pos P d) (B H : Table P d (σ → K))
    (he : ∀ k, Earlier k i → B k = H k) (x : σ) :
    (scalar (B j x) : Plane σ K) * (tiltedT i ^ ord j * tiltedZ i ^ deg j) -
    scalar (H j x) * (tiltedT i ^ ord j * tiltedZ i ^ deg j) =
    X ^ threshold i * shiftedTerm i j (delta B H j x) := by
  unfold shiftedTerm
  by_cases h : threshold i ≤ weight i j
  · rw [if_pos h, tilted_monomial]
    have hw : X ^ weight i j =
        (X : Plane σ K) ^ threshold i * X ^ (weight i j - threshold i) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [hw]
    have hc : (C (C (MvPolynomial.C (delta B H j x)) * X ^ deg j) : Plane σ K) =
        scalar (delta B H j x) * externalVar ^ deg j := by
      rw [map_mul, map_pow]
      rfl
    have hm : (scalar (delta B H j x) : Plane σ K) = scalar (B j x) - scalar (H j x) :=
      map_sub scalar _ _
    rw [hc, hm]
    ring
  · have hj := he j ((earlier_iff_weight i j).mpr (.inl (Nat.lt_of_not_ge h)))
    erw [if_neg h, hj, sub_self, mul_zero]

/-- Divisibility by the full precision after substitution.  This is an
exact polynomial identity with a polynomial quotient. -/
theorem body_difference (i : Pos P d) (slice : Slice P σ K)
    (B H : Table P d (σ → K)) (he : ∀ j, Earlier j i → B j = H j) (x : σ) :
    body (tiltedT i) (tiltedZ i) slice B x - body (tiltedT i) (tiltedZ i) slice H x =
    X ^ threshold i * shift i B H x := by
  unfold body shift
  erw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => term_difference i j B H he x

/-- One ring endomorphism implements both the slope and the translation
in the independent noise variables. -/
def transform (i : Pos P d) (D : σ → Plane σ K) : Plane σ K →+* Plane σ K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (MvPolynomial.eval₂Hom scalar (fun x => noise x + D x))
      (tiltedZ i))
    (tiltedT i)

@[simp] theorem transform_scalar (i : Pos P d) (D : σ → Plane σ K) (r : K) :
    transform i D (scalar r) = scalar r := by
  simp [transform, scalar]

@[simp] theorem transform_noise (i : Pos P d) (D : σ → Plane σ K) (x : σ) :
    transform i D (noise x) = noise x + D x := by
  simp [transform, noise]

@[simp] theorem transform_ext (i : Pos P d) (D : σ → Plane σ K) :
    transform i D externalVar = tiltedZ i := by
  simp [transform, externalVar]

@[simp] theorem transform_X (i : Pos P d) (D : σ → Plane σ K) :
    transform i D X = tiltedT i := by
  simp [transform]

@[simp] theorem transform_body (i : Pos P d) (D : σ → Plane σ K)
    (slice : Slice P σ K) (H : Table P d (σ → K)) (x : σ) :
    transform i D (body X externalVar slice H x) =
      body (tiltedT i) (tiltedZ i) slice H x := by
  simp only [body, map_sum, map_mul, map_add, map_pow, transform_scalar,
    transform_X, transform_ext]

theorem transform_table (i : Pos P d) (slice : Slice P σ K)
    (B H : Table P d (σ → K)) (he : ∀ j, Earlier j i → B j = H j)
    (f : Test σ K) :
    transform i (shift i B H) (atTable X externalVar slice H f) =
      atTable (tiltedT i) (tiltedZ i) slice B f := by
  unfold atTable
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr _ _ rfl
  · exact RingHom.ext (transform_scalar _ _)
  · funext x
    rw [map_add, transform_body, map_mul, map_pow, transform_X, transform_noise,
      tilted_precision]
    have h := body_difference i slice B H he x
    rw [mul_add, ← h]
    ring

def translated (D : σ → Plane σ K) (x : σ) : Curve σ K :=
  C (MvPolynomial.X x) + (D x).coeff 0

private theorem transform_constant (i : Pos P d) (D : σ → Plane σ K)
    (g : Test σ K) :
    (transform i D (C (C g))).coeff 0 = along (translated D) g := by
  induction g using MvPolynomial.induction_on with
  | C r =>
      change (transform i D (scalar r)).coeff 0 = _
      rw [transform_scalar, along_C]
      exact coeff_C_zero
  | add f g hf hg =>
      simp only [map_add, coeff_add, hf, hg]
  | mul_X f x hf =>
      simp only [map_mul, mul_coeff_zero, hf, along_X]
      change _ * (transform i D (noise x)).coeff 0 = _
      rw [transform_noise, coeff_add]
      unfold noise translated
      rw [coeff_C_zero]

private theorem transform_curve (i : Pos P d) (D : σ → Plane σ K)
    (q : Curve σ K) :
    (transform i D (C q)).coeff 0 = along (translated D) (q.coeff 0) := by
  have h : (constantCoeff.comp (transform i D)).comp C =
      (along (translated D)).comp constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, constantCoeff_apply, coeff_C_zero]
      exact transform_constant i D a
    · change (transform i D externalVar).coeff 0 = along (translated D) (X.coeff 0)
      rw [transform_ext, coeff_X_zero, map_zero, tiltedZ, mul_coeff_zero, coeff_X_pow,
        if_neg (Ne.symm (Nat.ne_of_gt (gap_pos i))), mul_zero]
  exact RingHom.congr_fun h q

def origin (G : Plane σ K) : Test σ K := (G.coeff 0).coeff 0

/-- Both substituted variables have strictly positive outer order.  Hence
the reduced quotient remembers only the common origin and the line residue. -/
theorem transform_origin (i : Pos P d) (D : σ → Plane σ K) (G : Plane σ K) :
    (transform i D G).coeff 0 = along (translated D) (origin G) := by
  have h : constantCoeff.comp (transform i D) =
      (along (translated D)).comp (constantCoeff.comp constantCoeff) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, constantCoeff_apply, coeff_C_zero]
      exact transform_curve i D a
    · change (transform i D X).coeff 0 = along (translated D) (origin X)
      rw [transform_X, tiltedT, coeff_X_pow, if_neg (Ne.symm (Nat.ne_of_gt (deg_pos i)))]
      simp [origin]
  exact RingHom.congr_fun h G

/-- The computable observation from the candidate, before taking the
constant and the currently required coefficient in the external parameter. -/
def observation (slice : Slice P σ K) (B : Table P d (σ → K))
    (i : Pos P d) (f : Test σ K) (e : Nat) : Curve σ K :=
  (atTable (tiltedT i) (tiltedZ i) slice B f).coeff (deg i * e)

/-- The only test hypothesis is a normalized divisibility identity on
the true lift. No hypothesis on test values of the candidate is used. -/
theorem observation_eq (i : Pos P d) (slice : Slice P σ K)
    (B H : Table P d (σ → K)) (he : ∀ j, Earlier j i → B j = H j)
    (f : Test σ K) (e : Nat) (G : Plane σ K)
    (hn : atTable X externalVar slice H f = X ^ e * G) :
    observation slice B i f e = along (translated (shift i B H)) (origin G) := by
  have ht := congrArg (transform i (shift i B H)) hn
  rw [transform_table i slice B H he, map_mul, map_pow, transform_X,
    tiltedT, ← pow_mul] at ht
  unfold observation tiltedT
  rw [ht, coeff_X_pow_mul', if_pos (Nat.le_refl _), Nat.sub_self, transform_origin]

end WSlope

end
