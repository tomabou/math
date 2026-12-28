import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.Content
import WeightedEdmonds.Model.Matrix

/-
Bounded monic long division. A step cancels the leading term of the
remainder or leaves an already finished pair unchanged.
-/

noncomputable section
namespace RCost.Physical.Long
open Polynomial
open scoped Classical

variable {K : Type} [Field K] {f g q r : Polynomial K}

def term (g r : Polynomial K) :=
  C r.leadingCoeff * Polynomial.X ^ (r.natDegree - g.natDegree)

def active (g r : Polynomial K) := r ≠ 0 ∧ g.natDegree ≤ r.natDegree

def move (g q r : Polynomial K) :=
  if active g r then (q + term g r, r - g * term g r) else (q,r)

def run (f g : Polynomial K) : ℕ → Polynomial K × Polynomial K
  | 0 => (0,f)
  | i+1 => move g (run f g i).1 (run f g i).2

def Good (f g : Polynomial K) (i : ℕ) (q r : Polynomial K) :=
  r + g * q = f ∧ q.natDegree ≤ f.natDegree ∧ r.natDegree ≤ f.natDegree ∧
    (active g r → r.natDegree + i ≤ f.natDegree)

theorem term_bound (g r : Polynomial K) : (term g r).natDegree ≤ r.natDegree := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,natDegree_X_pow,zero_add]
  exact Nat.sub_le ..

theorem decrease (hg : Monic g) (hr : active g r) :
    degree (r - g * term g r) < degree r := by
  apply div_wf_lemma _ hg
  refine ⟨?_,hr.1⟩
  rw [degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hr.1]
  exact Nat.cast_le.mpr hr.2

theorem advance {i : ℕ} (hg : Monic g) (h : Good f g i q r) :
    Good f g (i+1) (move g q r).1 (move g q r).2 := by
  unfold move
  by_cases hr : active g r
  · rw [if_pos hr]
    obtain ⟨he,hq,hb,hc⟩ := h
    have hd := decrease hg hr
    refine ⟨?_,(natDegree_add_le ..).trans (max_le hq ((term_bound ..).trans hb)),
      (natDegree_le_natDegree hd.le).trans hb,?_⟩
    · dsimp only
      rw [mul_add,add_comm (g*q),← add_assoc,sub_add_cancel,he]
    · intro hh
      have hv := natDegree_lt_natDegree hh.1 hd
      have hw := hc hr
      dsimp only at hv ⊢
      omega
  · rw [if_neg hr]
    exact ⟨h.1,h.2.1,h.2.2.1,fun a => False.elim (hr a)⟩

theorem good (f : Polynomial K) (hg : Monic g) (i : ℕ) :
    Good f g i (run f g i).1 (run f g i).2 := by
  induction i with
  | zero => simp [run,Good]
  | succ i ih => exact advance hg ih

theorem finish (f : Polynomial K) (hg : Monic g) :
    f /ₘ g = (run f g (f.natDegree+1)).1 ∧
    f %ₘ g = (run f g (f.natDegree+1)).2 := by
  have h := good f hg (f.natDegree+1)
  apply div_modByMonic_unique _ _ hg
  refine ⟨h.1,?_⟩
  by_contra! hn
  have hne := ne_zero_of_degree_ge_degree hn hg.ne_zero
  have hh := h.2.2.2 ⟨hne,natDegree_le_natDegree hn⟩
  omega

end RCost.Physical.Long

end

noncomputable section
namespace RCost.Physical
open Polynomial GCDMonoid
open scoped Classical

variable {K : Type} [Field K]

namespace Euclid

variable {f g p q : Polynomial K}

theorem gcd_step (p q : Polynomial K) : gcd q (p % q) = gcd p q := by
  rw [gcd_comm p q]
  apply Eq.symm
  apply gcd_eq_of_dvd_sub_right
  rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
  exact dvd_mul_right ..

def move (p q : Polynomial K) := if q = 0 then (p,q) else (q,p % q)

def run (f g : Polynomial K) : ℕ → Polynomial K × Polynomial K
  | 0 => (f,g)
  | i+1 => move (run f g i).1 (run f g i).2

def Good (f g : Polynomial K) (i : ℕ) (p q : Polynomial K) :=
  gcd p q = gcd f g ∧ p.natDegree ≤ max f.natDegree g.natDegree ∧
    q.natDegree ≤ g.natDegree ∧ (q ≠ 0 → q.natDegree + i ≤ g.natDegree)

theorem advance {i : ℕ} (h : Good f g i p q) :
    Good f g (i+1) (move p q).1 (move p q).2 := by
  obtain ⟨hg,hp,hq,hh⟩ := h
  unfold move
  by_cases h : q = 0
  · rw [if_pos h]
    exact ⟨hg,hp,hq,fun a => False.elim (a h)⟩
  · rw [if_neg h]
    have hd := degree_mod_lt p h
    refine ⟨(gcd_step ..).trans hg,hq.trans (le_max_right ..),
      (natDegree_le_natDegree hd.le).trans hq,?_⟩
    intro hu
    have hv := natDegree_lt_natDegree hu hd
    have hw := hh h
    dsimp only at hv ⊢
    omega

theorem good (f g : Polynomial K) (i : ℕ) :
    Good f g i (run f g i).1 (run f g i).2 := by
  induction i with
  | zero => exact ⟨rfl,le_max_left ..,le_rfl,fun _ => le_rfl⟩
  | succ i ih => exact advance ih

theorem finish (f g : Polynomial K) :
    normalize (run f g (g.natDegree+1)).1 = gcd f g := by
  have h := good f g (g.natDegree+1)
  have hz : (run f g (g.natDegree+1)).2 = 0 := by
    by_contra h0
    have := h.2.2.2 h0
    omega
  have := h.1
  rw [hz,gcd_zero_right] at this
  exact this

end Euclid
end RCost.Physical

end

noncomputable section
namespace RCost.Physical
open Cost Polynomial

variable {K : Type} [Field K]

def vector (f : Polynomial K) : Val K :=
  .vec (f.natDegree+1) fun i => .fld (f.coeff i.val)

theorem vector_height (f : Polynomial K) :
    (vector f).height (fun _ => 0) ≤ f.natDegree + 2 :=
  max_le (nb_le _) (Finset.sup_le fun _ _ => Nat.zero_le _)

end RCost.Physical

end

/-
Field-uniform numerical centers. The classifier appears only in the
type of the tape, never as a machine operand.
-/

noncomputable section
namespace UCost.RCost

variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n : X → ℕ}
    {θ : (x : X) → Fin (n x) → S.k (χ x)}

def Center (E : Env S χ) (θ : (x : X) → Fin (n x) → S.k (χ x)) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      F D (fun y => θ (σ y) (i y))

theorem Center.comp (h : Center E θ) (e : From E σ D) :
    Center D (fun y => θ (σ y)) :=
  fun f i hi => h (e.trans f) i hi

theorem Center.pack (h : Center E θ) (hn : N E n) :
    P E (fun x => .vec (n x) (fun i => enc (S.H (χ x)) (θ x i))) :=
  P.vec hn (fun e i hi => (h e i hi).code)

end UCost.RCost

end

/-
Cost calculus on the physical field. In this cost model every field
atom is a unit register (height zero). No supply of distinct constants
or infinite-field assumption is used.
-/

noncomputable section
namespace UCost.RCost.Physical
def fieldSpec {J : Type} (K : J → Type) [∀ i, Field (K i)] : Spec where
  I := J
  K := K
  physical := by infer_instance
  H _ _ := 0
  k i := RatFunc (K i)
  working := by infer_instance

abbrev Tape {J : Type} (K : J → Type) [∀ i, Field (K i)] {X : Type} (χ : X → J) :=
  Env (fieldSpec K) χ

variable {J : Type} {K : J → Type} [∀ i, Field (K i)] {X Y : Type} {χ : X → J} {E : Tape K χ} {σ : Y → X} {D : Tape K (χ ∘ σ)} {a b : (x : X) → K (χ x)}

def Scalar (E : Tape K χ) (a : (x : X) → K (χ x)) := P E (fun x => .fld (a x))

namespace Scalar

theorem code (h : Scalar E a) : P E (fun x => .fld (a x)) := h

theorem comp (h : Scalar E a) (e : From E σ D) : Scalar D (fun y => a (σ y)) :=
  h.code.comp e

theorem zero : Scalar E (fun x => (0 : K (χ x))) :=
  (P.input _).op .zeroK (fun _ => rfl) (.const 0)

theorem one : Scalar E (fun x => (1 : K (χ x))) :=
  (P.input _).op .oneK (fun _ => rfl) (.const 0)

theorem neg (h : Scalar E a) : Scalar E (fun x => -a x) :=
  h.code.op .negK (fun _ => rfl) (.const 0)

theorem inv (h : Scalar E a) : Scalar E (fun x => (a x)⁻¹) :=
  h.code.op .invK (fun _ => rfl) (.const 0)

theorem add (h : Scalar E a) (g : Scalar E b) : Scalar E (fun x => a x + b x) :=
  (h.code.pair g.code).op .addK (fun _ => rfl) (.const 0)

theorem mul (h : Scalar E a) (g : Scalar E b) : Scalar E (fun x => a x * b x) :=
  (h.code.pair g.code).op .mulK (fun _ => rfl) (.const 0)

theorem eq_zero (h : Scalar E a) : B E (fun x => a x = 0) :=
  h.code.test .isZero fun _ => rfl

theorem ne_zero (h : Scalar E a) : B E (fun x => a x ≠ 0) := h.eq_zero.not

theorem branch {p : X → Prop} [DecidablePred p] (hp : B E p)
    (h : Scalar E a) (g : Scalar E b) :
    Scalar E (fun x => if p x then a x else b x) :=
  (P.branch hp h.code g.code).congr fun _ => by dsimp only; split <;> rfl

theorem sum_range {n : X → ℕ} (hn : N E n) {f : (x : X) → ℕ → K (χ x)}
    (h : ∀ {Y : Type} {σ : Y → X} {D : Tape K (χ ∘ σ)}, From E σ D →
      ∀ i : Y → ℕ, N D i → Scalar D (fun y => f (σ y) (i y))) :
    Scalar E (fun x => ∑ i ∈ Finset.range (n x), f x i) := by
  apply P.loop hn (a := fun x i => .fld (∑ j ∈ Finset.range i, f x j))
  · simpa using (Scalar.zero (E := E)).code
  · intro Y σ D e i hi _ hs
    have hg : Scalar D (fun y => ∑ j ∈ Finset.range (i y), f (σ y) j) := hs
    exact (hg.add (h e i hi)).code.congr fun _ => by simp [Finset.sum_range_succ]
  · exact ⟨_,Bits.const 0,fun _ _ _ => le_rfl⟩

end Scalar
end UCost.RCost.Physical

end

/-
Variant of Cost.CP and its degree scan for physical atoms.
An explicit coefficient bound and a random-access coefficient program
suffice to build a canonical vector with no trailing zero coefficients.
-/

noncomputable section
namespace UCost.RCost.Physical
open Polynomial

variable {J : Type} {K : J → Type} [∀ i, Field (K i)] {X Y : Type} {χ : X → J} {E : Tape K χ} {σ : Y → X} {D : Tape K (χ ∘ σ)} {n : X → ℕ} {p q : (x : X) → Polynomial (K (χ x))}

structure Dense (E : Tape K χ) (f : (x : X) → Polynomial (K (χ x))) : Prop where
  bound : ∃ n, N E n ∧ ∀ x, (f x).natDegree ≤ n x
  read : ∀ {Y : Type} {σ : Y → X} {D : Tape K (χ ∘ σ)}, From E σ D →
    ∀ i : Y → ℕ, N D i → Scalar D (fun y => (f (σ y)).coeff (i y))

namespace Dense

theorem comp (h : Dense E p) (e : From E σ D) : Dense D (fun y => p (σ y)) := by
  obtain ⟨n,hn,hb⟩ := h.bound
  exact ⟨⟨_,hn.comp e,fun y => hb (σ y)⟩, fun g => h.read (e.trans g)⟩

theorem congr (h : Dense E p) (e : ∀ x, p x = q x) : Dense E q := (funext e) ▸ h

theorem coeff (h : Dense E p) (hn : N E n) :
    Scalar E (fun x => (p x).coeff (n x)) := h.read (.refl E) _ hn

theorem C {f : (x : X) → K (χ x)} (hf : Scalar E f) : Dense E (fun x => Polynomial.C (f x)) := by
  refine ⟨⟨_,N.const 0,fun _ => (natDegree_C _).le⟩,?_⟩
  intro Y σ D e i hi
  simp only [coeff_C]
  exact Scalar.branch (hi.eq (.const _)) (hf.comp e) Scalar.zero

theorem zero : Dense E (fun x => (0 : Polynomial (K (χ x)))) :=
  (Dense.C Scalar.zero).congr fun _ => map_zero _

theorem one : Dense E (fun x => (1 : Polynomial (K (χ x)))) :=
  (Dense.C Scalar.one).congr fun _ => map_one _

theorem X_pow (hn : N E n) :
    Dense E (fun x => (Polynomial.X : Polynomial (K (χ x))) ^ n x) := by
  refine ⟨⟨_,hn,fun _ => (natDegree_X_pow _).le⟩,?_⟩
  intro Y σ D e i hi
  simp only [coeff_X_pow]
  exact Scalar.branch (hi.eq (hn.comp e)) Scalar.one Scalar.zero

theorem add (hp : Dense E p) (hq : Dense E q) :
    Dense E (fun x => p x + q x) := by
  obtain ⟨_,hn,hb⟩ := hp.bound
  obtain ⟨_,hm,hc⟩ := hq.bound
  refine ⟨⟨_,hn.max hm,fun x => (natDegree_add_le ..).trans (max_le_max (hb x) (hc x))⟩,?_⟩
  intro Y σ D e i hi
  simp only [coeff_add]
  exact (hp.read e i hi).add (hq.read e i hi)

theorem neg (hp : Dense E p) : Dense E (fun x => -p x) := by
  obtain ⟨_,hn,hb⟩ := hp.bound
  refine ⟨⟨_,hn,fun x => by rw [natDegree_neg]; exact hb x⟩,?_⟩
  intro Y σ D e i hi
  simp only [coeff_neg]
  exact (hp.read e i hi).neg

theorem sub (hp : Dense E p) (hq : Dense E q) : Dense E (fun x => p x - q x) :=
  (hp.add hq.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem mul (hp : Dense E p) (hq : Dense E q) :
    Dense E (fun x => p x * q x) := by
  obtain ⟨_,hn,hb⟩ := hp.bound
  obtain ⟨_,hm,hc⟩ := hq.bound
  refine ⟨⟨_,hn.add hm,fun x => natDegree_mul_le.trans (Nat.add_le_add (hb x) (hc x))⟩,?_⟩
  intro Y σ D e i hi
  simp only [UCost.CP.convolution]
  apply Scalar.sum_range (hi.add (.const 1))
  intro Z τ U g j hj
  exact (hp.read (e.trans g) _ hj).mul (hq.read (e.trans g) _ ((hi.comp g).sub hj))

theorem natDegree (h : Dense E p) : N E (fun x => (p x).natDegree) := by
  obtain ⟨n,hn,hb⟩ := h.bound
  let f (x : X) (i : Fin (n x+1)) := (p x).coeff (n x-i.val) ≠ 0
  have hv : N E (fun x => first (n x+1) (f x)) := by
    apply N.first (hn.add (.const 1))
    intro Y σ D e i hi
    exact (h.read e _ ((hn.comp e).sub hi)).ne_zero
  apply (hn.sub hv).congr
  intro x
  by_cases hp : p x = 0
  · have hs := first_le (n x+1) (f x)
    have hh : ¬first (n x + 1) (f x) < n x + 1 := by
      rw [first_lt_iff]
      simp [f,hp]
    rw [hp,natDegree_zero]
    omega
  · let r : Fin (n x+1) := ⟨n x - (p x).natDegree, by omega⟩
    have hr : f x r := by
      unfold f
      rw [show n x - r.val = (p x).natDegree by have := hb x; dsimp [r]; omega,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hp
    have hm := first_min r hr
    have hk : (p x).coeff (n x - first (n x+1) (f x)) ≠ 0 :=
      first_ok (hm.trans_lt r.isLt)
    have hd := le_natDegree_of_ne_zero hk
    dsimp [r] at hm
    have := hb x
    omega

theorem lead (h : Dense E p) : Scalar E (fun x => (p x).leadingCoeff) :=
  h.coeff h.natDegree

theorem eq_zero (h : Dense E p) : B E (fun x => p x = 0) :=
  h.lead.eq_zero.congr fun _ => leadingCoeff_eq_zero

theorem ne_zero (h : Dense E p) : B E (fun x => p x ≠ 0) := h.eq_zero.not

end Dense
end UCost.RCost.Physical

end

/-
Canonical vectors for polynomials, and decoding from a machine state.
The zero polynomial has vector length one.
-/

noncomputable section
namespace UCost.RCost.Physical
open Polynomial

variable {J : Type} {K : J → Type} [∀ i, Field (K i)] {X : Type} {χ : X → J} {E : Tape K χ} {p q : (x : X) → Polynomial (K (χ x))}

export _root_.RCost.Physical (vector vector_height)

namespace Dense

theorem small (h : Dense E p) : Small E (fun x => (p x).natDegree) := h.natDegree.small

theorem code (h : Dense E p) : P E (fun x => vector (p x)) := by
  unfold vector
  apply P.vec (h.natDegree.add (.const 1))
  intro Y σ D e i hi
  exact (h.read e _ hi).code

theorem of_code (h : P E (fun x => vector (p x)))
    (hb : Small E (fun x => (p x).natDegree)) : Dense E p := by
  have hv : N E (fun x => (p x).natDegree + 1) :=
    ⟨h.op .length (fun _ => rfl) ((hb.add (.const 1)).nb.bits),hb.add (.const 1)⟩
  refine ⟨⟨_,hv,fun _ => Nat.le_succ _⟩,?_⟩
  intro Y σ D e i hi
  apply P.split (hi.lt (hv.comp e))
  · intro Z τ U g hh
    unfold vector at h
    exact h.get_comp (e.trans g) (fun z => ⟨i (τ z),hh z⟩) (hi.comp g)
  · intro Z τ U g hh
    refine (Scalar.zero (E := U)).code.congr fun z => ?_
    have ht : ¬ i (τ z) < (p (σ (τ z))).natDegree + 1 := hh z
    dsimp only
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (p (σ (τ z))).natDegree < i (τ z))]

theorem split {b : X → Prop} (hb : B E b)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Tape K (χ ∘ σ)}, From E σ D →
      (∀ y, b (σ y)) → Dense D (fun y => p (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Tape K (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ b (σ y)) → Dense D (fun y => p (σ y))) :
    Dense E p := by
  apply of_code (P.split hb (fun e a => (l e a).code) (fun e a => (r e a).code))
  exact Small.split (p := b) (fun e a => (l e a).small) (fun e a => (r e a).small)

theorem branch {b : X → Prop} [DecidablePred b] (hb : B E b)
    (l : Dense E p) (r : Dense E q) : Dense E (fun x => if b x then p x else q x) :=
  Dense.split hb (fun e a => (l.comp e).congr fun y => (if_pos (a y)).symm)
    (fun e a => (r.comp e).congr fun y => (if_neg (a y)).symm)

end Dense
end UCost.RCost.Physical

end

/-
Polynomial-pair loops. The semantic pair at every time is bounded
in degree, allowing a fresh canonical vector to replace each operand
on every iteration.
-/

noncomputable section
namespace UCost.RCost.Physical
open Polynomial

variable {J : Type} {K : J → Type} [∀ i, Field (K i)] {X : Type} {χ : X → J} {E : Tape K χ}
    {n b : X → ℕ} {a r : (x : X) → ℕ → Polynomial (K (χ x))}

theorem pair_loop (hn : N E n) (hb : Small E b)
    (hbound : ∀ x i, i ≤ n x →
      (a x i).natDegree ≤ b x ∧ (r x i).natDegree ≤ b x)
    (ha : Dense E (fun x => a x 0)) (hr : Dense E (fun x => r x 0))
    (step : ∀ {Y : Type} {σ : Y → X} {D : Tape K (χ ∘ σ)}, From E σ D →
      ∀ i : Y → ℕ, N D i → (∀ y, i y < n (σ y)) →
        Dense D (fun y => a (σ y) (i y)) → Dense D (fun y => r (σ y) (i y)) →
        Dense D (fun y => a (σ y) (i y + 1)) ∧ Dense D (fun y => r (σ y) (i y + 1))) :
    Dense E (fun x => a x (n x)) ∧ Dense E (fun x => r x (n x)) := by
  have h : P E (fun x => .pair (vector (a x (n x))) (vector (r x (n x)))) := by
    apply P.loop hn (a := fun x i => .pair (vector (a x i)) (vector (r x i)))
      (ha.code.pair hr.code)
    · intro Y σ D e i hi hu hv
      have hb' := hb.comp e
      have hp (y : Y) := hbound (σ y) (i y) (hu y).le
      have hf : Dense D (fun y => a (σ y) (i y)) :=
        Dense.of_code hv.fst (hb'.mono fun y => (hp y).1)
      have hg : Dense D (fun y => r (σ y) (i y)) :=
        Dense.of_code hv.snd (hb'.mono fun y => (hp y).2)
      obtain ⟨hf',hg'⟩ := step e i hi hu hf hg
      exact hf'.code.pair hg'.code
    · refine ⟨_,hb.bits.add (.const 2),fun x i hi => ?_⟩
      obtain ⟨hf,hg⟩ := hbound x i hi
      exact max_le ((vector_height _).trans (Nat.add_le_add_right hf _))
        ((vector_height _).trans (Nat.add_le_add_right hg _))
  exact ⟨Dense.of_code h.fst (hb.mono fun x => (hbound x _ le_rfl).1),
    Dense.of_code h.snd (hb.mono fun x => (hbound x _ le_rfl).2)⟩

end UCost.RCost.Physical

end

/-
Costed monic division and Euclidean division, including a zero divisor.
-/

noncomputable section
namespace UCost.RCost.Physical
open Polynomial
open scoped Classical

variable {J : Type} {K : J → Type} [∀ i, Field (K i)] {X : Type} {χ : X → J} {E : Tape K χ} {f g q r : (x : X) → Polynomial (K (χ x))}

namespace Long
export _root_.RCost.Physical.Long (move run good finish active term)

theorem moving (hg : Dense E g) (hq : Dense E q) (hr : Dense E r) :
    Dense E (fun x => (move (g x) (q x) (r x)).1) ∧
    Dense E (fun x => (move (g x) (q x) (r x)).2) := by
  have h : B E (fun x => active (g x) (r x)) :=
    hr.ne_zero.and (hg.natDegree.le hr.natDegree)
  have hu : Dense E (fun x => term (g x) (r x)) :=
    (Dense.C hr.lead).mul (Dense.X_pow (hr.natDegree.sub hg.natDegree))
  exact ⟨(Dense.branch h (hq.add hu) hq).congr
      (fun x => by unfold move; split <;> rfl),
    (Dense.branch h (hr.sub (hg.mul hu)) hr).congr
      (fun x => by unfold move; split <;> rfl)⟩

theorem solve (hf : Dense E f) (hg : Dense E g) (hm : ∀ x, Monic (g x)) :
    Dense E (fun x => f x /ₘ g x) ∧ Dense E (fun x => f x %ₘ g x) := by
  let q x i := (run (f x) (g x) i).1
  let r x i := (run (f x) (g x) i).2
  have hb (x i) : (q x i).natDegree ≤ (f x).natDegree ∧
      (r x i).natDegree ≤ (f x).natDegree :=
    ⟨(good (f x) (hm x) i).2.1,(good (f x) (hm x) i).2.2.1⟩
  obtain ⟨hq,hr⟩ := pair_loop (a := q) (r := r) (hf.natDegree.add (.const 1))
    hf.small (fun x i _ => hb x i) Dense.zero hf
    (fun e _ _ _ a b => moving (hg.comp e) a b)
  exact ⟨hq.congr fun x => (finish _ (hm x)).1.symm,
    hr.congr fun x => (finish _ (hm x)).2.symm⟩

end Long

namespace Dense

theorem div (hf : Dense E f) (hg : Dense E g) :
    Dense E (fun x => f x / g x) := by
  apply Dense.split hg.eq_zero
  · intro Y σ D e h
    exact Dense.zero.congr fun y => by simp [h y]
  · intro Y σ D e h
    have hC := Dense.C (hg.comp e).lead.inv
    exact hC.mul (Long.solve (hf.comp e) ((hg.comp e).mul hC)
      (fun y => monic_mul_leadingCoeff_inv (h y))).1

theorem mod (hf : Dense E f) (hg : Dense E g) :
    Dense E (fun x => f x % g x) := by
  apply Dense.split hg.eq_zero
  · intro Y σ D e h
    exact (hf.comp e).congr fun y => by simp [h y]
  · intro Y σ D e h
    have hC := Dense.C (hg.comp e).lead.inv
    exact (Long.solve (hf.comp e) ((hg.comp e).mul hC)
      (fun y => monic_mul_leadingCoeff_inv (h y))).2

theorem normalize (hf : Dense E f) : Dense E (fun x => normalize (f x)) := by
  refine (hf.mul (Dense.C hf.lead.inv)).congr fun x => ?_
  by_cases h : f x = 0
  · simp [h]
  · rw [normalize_apply, coe_normUnit_of_ne_zero h]

end Dense
end UCost.RCost.Physical

end

/-
Euclidean reduction over an arbitrary physical field. The second
operand drops in degree at each unfinished iteration, so an explicitly
bounded number of iterations suffices for the normalized gcd.
-/

noncomputable section
namespace UCost.RCost.Physical
open Polynomial GCDMonoid
open scoped Classical

variable {J : Type} {K : J → Type} [∀ i, Field (K i)] {X : Type} {χ : X → J} {E : Tape K χ}

namespace Euclid

export _root_.RCost.Physical.Euclid (move run good finish)

theorem moving {p q : (x : X) → Polynomial (K (χ x))} (hp : Dense E p) (hq : Dense E q) :
    Dense E (fun x => (move (p x) (q x)).1) ∧
    Dense E (fun x => (move (p x) (q x)).2) :=
  ⟨(Dense.branch hq.eq_zero hp hq).congr fun x => by unfold move; split <;> rfl,
   (Dense.branch hq.eq_zero hq (hp.mod hq)).congr fun x => by unfold move; split <;> rfl⟩

end Euclid

open Euclid

theorem Dense.gcd {f g : (x : X) → Polynomial (K (χ x))} (hf : Dense E f) (hg : Dense E g) :
    Dense E (fun x => gcd (f x) (g x)) := by
  let p x i := (run (f x) (g x) i).1
  let q x i := (run (f x) (g x) i).2
  let b x := max (f x).natDegree (g x).natDegree
  have hb (x i) : (p x i).natDegree ≤ b x ∧ (q x i).natDegree ≤ b x :=
    ⟨(good (f x) (g x) i).2.1,(good (f x) (g x) i).2.2.1.trans (le_max_right ..)⟩
  have hp := (pair_loop (a := p) (r := q) (hg.natDegree.add (.const 1))
    (hf.small.max hg.small) (fun x i _ => hb x i) hf hg
    (fun _ _ _ _ a b => moving a b)).1
  exact hp.normalize.congr fun _ => finish ..

end UCost.RCost.Physical

end
