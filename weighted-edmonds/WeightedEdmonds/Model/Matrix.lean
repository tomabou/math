import WeightedEdmonds.Model.Iteration
import WeightedEdmonds.Scaling.Parametric

section
namespace Cost.CP
open Polynomial

theorem convolution {k : Type} [Field k] (f g : Polynomial k) (a : ℕ) :
    (f*g).coeff a = ∑ j ∈ Finset.range (a+1), f.coeff j * g.coeff (a-j) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j) a

end Cost.CP

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

variable [Work S] {n : X → ℕ}
  {A B : (x : X) → Matrix (Fin (n x)) (Fin (n x)) (S.k (χ x))}

/-- Uniform entry access to variable-size square matrices. -/
def Mat (E : Env S χ) (A : (x : X) → Matrix (Fin (n x)) (Fin (n x)) (S.k (χ x))) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ i j : (y : Y) → Fin (n (σ y)),
      N D (fun y => (i y).val) → N D (fun y => (j y).val) →
      F D (fun y => A (σ y) (i y) (j y))

namespace Mat

theorem comp (h : Mat E A) (e : From E σ D) :
    Mat D (fun y => A (σ y)) := fun g => h (e.trans g)

theorem sub (h : Mat E A) (h' : Mat E B) : Mat E (fun x => A x - B x) :=
  fun e i j hi hj => (h e i j hi hj).sub (h' e i j hi hj)

theorem mul (h : Mat E A) (hn : N E n) (h' : Mat E B) :
    Mat E (fun x => A x * B x) := by
  intro Y σ D e i j hi hj
  simp only [Matrix.mul_apply]
  apply F.sum (hn.comp e)
  intro Z τ U g z hz
  exact (h (e.trans g) _ z (hi.comp g) hz).mul (h' (e.trans g) z _ hz (hj.comp g))

theorem one : Mat E (fun x => (1 : Matrix (Fin (n x)) (Fin (n x)) (S.k (χ x)))) := by
  intro Y σ D e i j hi hj
  simp only [Matrix.one_apply,Fin.ext_iff]
  exact F.branch (hi.eq hj) F.one F.zero

theorem zero : Mat E (fun x => (0 : Matrix (Fin (n x)) (Fin (n x)) (S.k (χ x)))) :=
  fun _ _ _ _ _ => F.zero

end Mat
end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

open Polynomial
variable [Work S] {n : X → ℕ}
    {p q : (x : X) → Polynomial (S.k (χ x))}

/-- A coefficient oracle with a computable upper bound on degree.
Each operation is realized by a fixed program. -/
structure CP (E : Env S χ) (f : (x : X) → Polynomial (S.k (χ x))) : Prop where
  bound : ∃ n, N E n ∧ ∀ x, (f x).natDegree ≤ n x
  read : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ i : Y → ℕ, N D i → F D (fun y => (f (σ y)).coeff (i y))

namespace CP

theorem congr (h : CP E p) (e : ∀ x, p x = q x) : CP E q := (funext e) ▸ h

theorem C {f : (x : X) → S.k (χ x)} (hf : F E f) : CP E (fun x => Polynomial.C (f x)) := by
  refine ⟨⟨_,N.const 0,fun _ => (natDegree_C _).le⟩,?_⟩
  intro Y σ D e i hi
  simp only [coeff_C]
  exact F.branch (hi.eq (.const _)) (hf.comp e) F.zero

theorem zero : CP E (fun x => (0 : Polynomial (S.k (χ x)))) :=
  (CP.C F.zero).congr fun _ => map_zero _

theorem one : CP E (fun x => (1 : Polynomial (S.k (χ x)))) :=
  (CP.C F.one).congr fun _ => map_one _

theorem X_pow (hn : N E n) :
    CP E (fun x => (Polynomial.X : Polynomial (S.k (χ x))) ^ n x) := by
  refine ⟨⟨_,hn,fun _ => (natDegree_X_pow _).le⟩,?_⟩
  intro Y σ D e i hi
  simp only [coeff_X_pow]
  exact F.branch (hi.eq (hn.comp e)) F.one F.zero

theorem add (hp : CP E p) (hq : CP E q) :
    CP E (fun x => p x + q x) := by
  obtain ⟨_,hn,hb⟩ := hp.bound
  obtain ⟨_,hm,hc⟩ := hq.bound
  refine ⟨⟨_,hn.max hm,fun x => (natDegree_add_le ..).trans (max_le_max (hb x) (hc x))⟩,?_⟩
  intro Y σ D e i hi
  simp only [coeff_add]
  exact (hp.read e i hi).add (hq.read e i hi)

export Cost.CP (convolution)

theorem mul (hp : CP E p) (hq : CP E q) :
    CP E (fun x => p x * q x) := by
  obtain ⟨_,hn,hb⟩ := hp.bound
  obtain ⟨_,hm,hc⟩ := hq.bound
  refine ⟨⟨_,hn.add hm,fun x => natDegree_mul_le.trans (Nat.add_le_add (hb x) (hc x))⟩,?_⟩
  intro Y σ D e i hi
  simp only [convolution]
  apply F.sum_range (hi.add (.const 1))
  intro Z τ U g j hj _
  exact (hp.read (e.trans g) _ hj).mul (hq.read (e.trans g) _ ((hi.comp g).sub hj))

theorem pow_const (hp : CP E p) (m : ℕ) : CP E (fun x => p x ^ m) := by
  induction m with
  | zero => simpa using (CP.one (E := E))
  | succ j ih => exact (ih.mul hp).congr fun _ => (pow_succ ..).symm

variable {A : Type}
theorem sum_finset (s : Finset A) {f : (x : X) → A → Polynomial (S.k (χ x))}
    (h : ∀ i ∈ s, CP E (fun x => f x i)) : CP E (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CP.zero (E := E))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem sum_const [Fintype A] {f : (x : X) → A → Polynomial (S.k (χ x))} (h : ∀ i, CP E (fun x => f x i)) :
    CP E (fun x => ∑ i, f x i) := CP.sum_finset _ (fun i _ => h i)

theorem prod_finset (s : Finset A) {f : (x : X) → A → Polynomial (S.k (χ x))}
    (h : ∀ i ∈ s, CP E (fun x => f x i)) : CP E (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CP.one (E := E))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod_const [Fintype A] {f : (x : X) → A → Polynomial (S.k (χ x))} (h : ∀ i, CP E (fun x => f x i)) :
    CP E (fun x => ∏ i, f x i) := CP.prod_finset _ (fun i _ => h i)

/-- Only for a fixed index type independent of all input dimensions. -/
theorem det [Fintype A] [DecidableEq A] {M : (x : X) → Matrix A A (Polynomial (S.k (χ x)))}
    (h : ∀ i j, CP E (fun x => M x i j)) : CP E (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  apply CP.sum_const
  intro s
  refine CP.mul ?_ (CP.prod_const (fun i => h (s i) i))
  exact (CP.C (F.integer _)).congr fun _ => map_intCast _ _

end CP
end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

open Polynomial
variable [Work S] {n : X → ℕ}
    {p q : (x : X) → Polynomial (S.k (χ x))}

namespace CP

theorem eq_zero (h : CP E p) : B E (fun x => p x = 0) := by
  obtain ⟨n,hn,hb⟩ := h.bound
  have hz : B E (fun x => ∀ i : Fin (n x + 1), (p x).coeff i.val = 0) := by
    apply B.all (hn.add (.const 1))
    intro Y σ D e i hi
    exact (h.read e _ hi).eq F.zero
  apply hz.congr
  intro x
  constructor
  · intro hp
    by_contra hn
    exact (leadingCoeff_ne_zero.mpr hn) (hp ⟨_,Nat.lt_succ_of_le (hb x)⟩)
  · intro hp i
    rw [hp,coeff_zero]

theorem trail (h : CP E p) : N E (fun x => (p x).natTrailingDegree) := by
  obtain ⟨n,hn,hb⟩ := h.bound
  let f (x : X) (i : Fin (n x+1)) := (p x).coeff i.val ≠ 0
  have hv : N E (fun x => first (n x+1) (f x)) := by
    apply N.first (hn.add (.const 1))
    intro Y σ D e i hi
    exact (h.read e _ hi).ne F.zero
  classical
  apply (N.branch h.eq_zero (.const 0) hv).congr
  intro x
  split
  · next hx => rw [hx,natTrailingDegree_zero]
  · next hx =>
    have hr : (p x).coeff (p x).natTrailingDegree ≠ 0 :=
      trailingCoeff_nonzero_iff_nonzero.mpr hx
    have ht := Nat.lt_succ_of_le ((le_natDegree_of_ne_zero hr).trans (hb x))
    have hm := first_min (p := f x) ⟨_,ht⟩ hr
    refine le_antisymm hm (le_of_not_gt ?_)
    intro hl
    exact (first_ok (hm.trans_lt ht)) (coeff_eq_zero_of_lt_natTrailingDegree hl)

end CP
end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

open Polynomial
variable [Work S] {n : X → ℕ}
    {p q : (x : X) → Polynomial (S.k (χ x))}

open WScaling.Change Weighted.Gauss

namespace CP
variable {L Γ : S.I → Type} [∀ i, Field (L i)] [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    {u : ∀ i, Valuation (L i) (Γ i)} {r : ∀ i, Data (u i) (S.k i)} {T : ∀ i, L i} (l : ∀ i, Series (r i) (T i))

/-- All valuations in the observer comparisons are obtained by coefficient
scans over the working field. The valued field occurs only in the specification. -/
theorem leVal (hp : CP E p) (hq : CP E q) :
    B E (fun x => u (χ x) ((l (χ x)).eval (p x)) ≤ u (χ x) ((l (χ x)).eval (q x))) := by
  apply (hp.eq_zero.or (hq.eq_zero.not.and (hq.trail.le hp.trail))).congr
  intro x
  by_cases hz : p x = 0
  · rw [hz,map_zero,map_zero]
    exact iff_of_true (Or.inl rfl) zero_le'
  rw [or_iff_right hz]
  by_cases ht : q x = 0
  · rw [ht,map_zero,map_zero]
    exact iff_of_false (fun h => h.1 rfl) (not_le.mpr ((u (χ x)).pos_iff.mpr ((l (χ x)).eval_ne hz)))
  rw [and_iff_right ht,(l (χ x)).eval_order hz,(l (χ x)).eval_order ht,
    pow_le_pow_iff_right_of_lt_one₀ ((u (χ x)).pos_iff.mpr (l (χ x)).nz) (l (χ x)).small]

end CP

namespace Image

end Image
end UCost

end
