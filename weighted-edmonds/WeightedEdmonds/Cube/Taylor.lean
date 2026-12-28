import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import WeightedEdmonds.Cube.Minors

/-!
# Contraction of the pivot coordinates

The inputs are centered polynomial coordinates. One iteration raises the
order of the difference of two inputs that agree in all free coordinates.
After D iterations, starting with all pivot coordinates set to zero gives
identical coefficients through order D. This proves dependence on the
free coordinates by directly comparing the two polynomial maps.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I J K L : Type*} [Field L] [Fintype J] [DecidableEq I]

/-- The matrix V is supported on the pivot rows. On the pivot columns
of the centered Jacobian it acts as a left inverse. -/
structure Pivot (I J L : Type*) [Field L] [Fintype J] [DecidableEq I] where
  f : J → MvPolynomial I L
  V : I → J → L
  free : Set I
  zero : ∀ j, coeff 0 (f j) = 0
  fixed : ∀ i ∈ free, ∀ j, V i j = 0
  inverse : ∀ i a, a ∉ free → (∑ j, V i j * jac (f j) a) = if i = a then 1 else 0

namespace Pivot

variable (P : Pivot I J L)

/-- Apply one correction to a polynomial map with arbitrary source K. -/
def move (u : I → MvPolynomial K L) (i : I) : MvPolynomial K L :=
  u i - ∑ j, C (P.V i j) * subst u (P.f j)

/-- Compose the correction D times. -/
def iter (u : I → MvPolynomial K L) : ℕ → I → MvPolynomial K L
  | 0 => u
  | D+1 => P.move (iter u D)

theorem move_free (u : I → MvPolynomial K L) (i : I) (hi : i ∈ P.free) :
    P.move u i = u i := by
  simp [move,P.fixed _ hi]

theorem iter_free (u : I → MvPolynomial K L) (D : ℕ) (i : I) (hi : i ∈ P.free) :
    P.iter u D i = u i := by
  induction D with
  | zero => rfl
  | succ D ih => rw [iter,P.move_free _ _ hi,ih]

variable {u v : I → MvPolynomial K L}

theorem move_positive (hu : ∀ i, Order 1 (u i)) (i : I) : Order 1 (P.move u i) := by
  apply (hu i).sub
  exact Order.sum _ _ fun j _ => (subst_positive hu (P.zero j)).mul_left _

theorem iter_positive (hu : ∀ i, Order 1 (u i)) (D : ℕ) : ∀ i, Order 1 (P.iter u D i) := by
  induction D with
  | zero => exact hu
  | succ D ih => exact P.move_positive ih

variable [Fintype I]

theorem cancel_linear (w : I → MvPolynomial K L) (hw : ∀ i ∈ P.free, w i = 0)
    (i : I) : (∑ j, C (P.V i j) * lin (P.f j) w) = w i := by
  simp only [lin,Finset.mul_sum,← mul_assoc,← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← map_sum]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ P.free
    · rw [hw i hi,mul_zero]
    · rw [P.inverse i i hi,if_pos rfl,map_one,one_mul]
  · intro a _ ha
    by_cases h : a ∈ P.free
    · rw [hw a h,mul_zero]
    · rw [P.inverse i a h,if_neg (Ne.symm ha),map_zero,zero_mul]
  · simp

/-- A correction raises the order of agreement on each pivot. -/
theorem contract {n : ℕ} (hu : ∀ i, Order 1 (u i)) (hv : ∀ i, Order 1 (v i))
    (hfree : ∀ i ∈ P.free, u i = v i) (hd : ∀ i, Order n (u i - v i))
    (i : I) : Order (n+1) (P.move u i - P.move v i) := by
  let w := fun i => u i - v i
  have hw : ∀ i ∈ P.free, w i = 0 := fun i hi => sub_eq_zero.mpr (hfree i hi)
  have he : P.move u i - P.move v i =
      (0 : MvPolynomial K L) -
      ∑ j, C (P.V i j) * (subst u (P.f j) - subst v (P.f j) - lin (P.f j) w) := by
    simp only [move,mul_sub,Finset.sum_sub_distrib,P.cancel_linear w hw]
    unfold w
    abel
  rw [he]
  apply (Order.zero _).sub
  exact Order.sum _ _ fun j _ => (linear_estimate (P.f j) hu hv hd).mul_left _

theorem iter_contract (hu : ∀ i, Order 1 (u i)) (hv : ∀ i, Order 1 (v i))
    (hfree : ∀ i ∈ P.free, u i = v i) (D : ℕ) :
    ∀ i, Order (D+1) (P.iter u D i - P.iter v D i) := by
  induction D with
  | zero => exact fun i => (hu i).sub (hv i)
  | succ D ih =>
    simp only [iter]
    apply P.contract (P.iter_positive hu D) (P.iter_positive hv D) _ ih
    intro i hi
    rw [P.iter_free _ _ _ hi,P.iter_free _ _ _ hi,hfree i hi]

section Rename

variable {K' : Type*}
omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem rename_subst (ρ : K → K') (u : I → MvPolynomial K L) (p : MvPolynomial I L) :
    rename ρ (subst u p) = subst (fun i => rename ρ (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [subst_C,subst_C,rename_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,subst_X,subst_X,hp]

omit [Fintype I] in
theorem rename_iter (ρ : K → K') (u : I → MvPolynomial K L) (D : ℕ) :
    ∀ i, rename ρ (P.iter u D i) = P.iter (fun i => rename ρ (u i)) D i := by
  induction D with
  | zero => exact fun _ => rfl
  | succ D ih =>
    intro i
    simp only [iter,move,map_sub,map_sum,map_mul,rename_C,rename_subst,ih]

end Rename

/-- Retain only the free variables, setting the remaining entries to zero. -/
def freeStart (i : I) : MvPolynomial P.free L := by
  classical
  exact if h : i ∈ P.free then X ⟨i,h⟩ else 0

def freeMap (i : I) : MvPolynomial I L := rename Subtype.val (P.freeStart i)

omit [Fintype I] in
theorem freeMap_eq (i : I) (h : i ∈ P.free) : P.freeMap i = X i := by
  simp [freeMap,freeStart,h]

omit [Fintype I] in
theorem freeMap_positive (i : I) : Order 1 (P.freeMap i) := by
  by_cases h : i ∈ P.free
  · rw [P.freeMap_eq i h]
    exact Order.var _
  · simp only [freeMap,freeStart,dif_neg h,map_zero]
    exact Order.zero _

/-- All positive jets through degree D use only the free coordinates. -/
theorem through_degree (D : ℕ) (i : I) (d : I →₀ ℕ) (hd : size d ≤ D) :
    coeff d (P.iter X D i) =
      coeff d (rename Subtype.val (P.iter P.freeStart D i)) := by
  rw [P.rename_iter]
  apply sub_eq_zero.mp
  rw [← coeff_sub]
  exact P.iter_contract Order.var P.freeMap_positive
    (fun i hi => (P.freeMap_eq i hi).symm) D i d (Nat.lt_succ_of_le hd)

end Pivot

end WeightedCube.Jet

end

/-!
# Counting the positive jets

Pad a multi-index of degree at most D by a dummy coordinate up to degree D.
This embeds the positive jets together with the zero jet into the multisets
of size D on one extra letter. The resulting bound is binomial(R+D,D)-1.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open Passage

variable {I J : Type*} {D : ℕ}

theorem size_multiset (d : I →₀ ℕ) : d.toMultiset.card = size d :=
  Finsupp.card_toMultiset d

theorem size_map (ρ : I → J) (d : I →₀ ℕ) :
    size (d.mapDomain ρ) = size d := by
  rw [← size_multiset,← Finsupp.toMultiset_map,Multiset.card_map,size_multiset]

@[simp] theorem size_single (i : I) (n : ℕ) : size (Finsupp.single i n) = n :=
  Finsupp.sum_single_index (h := fun _ n => n) rfl

/-- Positive coefficient positions through order D. -/
@[ext] structure Index (I : Type*) (D : ℕ) where
  d : I →₀ ℕ
  ne : d ≠ 0
  le : size d ≤ D

namespace Index

def exponent : Option (Index I D) → I →₀ ℕ
  | none => 0
  | some x => x.d

theorem exponent_le : ∀ a : Option (Index I D), size (exponent a) ≤ D
  | none => by simp [exponent]
  | some a => a.le

theorem exponent_injective : Function.Injective (exponent (I := I) (D := D)) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (b.ne hab.symm).elim
  | some a =>
    cases b with
    | none => exact (a.ne hab).elim
    | some b => exact congrArg some (Index.ext hab)

def pad (a : Option (Index I D)) : Option I →₀ ℕ :=
  (exponent a).mapDomain some + Finsupp.single none (D - size (exponent a))

theorem pad_size (a : Option (Index I D)) : size (pad a) = D := by
  rw [pad,size_add,size_map,size_single,Nat.add_sub_of_le (exponent_le a)]

theorem pad_some (a : Option (Index I D)) (i : I) : pad a (some i) = exponent a i := by
  rw [pad,Finsupp.add_apply,Finsupp.mapDomain_apply (Option.some_injective _)]
  simp

def encode (a : Option (Index I D)) : Sym (Option I) D :=
  ⟨(pad a).toMultiset,(size_multiset _).trans (pad_size a)⟩

theorem encode_injective : Function.Injective (encode (I := I) (D := D)) := by
  classical
  intro a b h
  apply exponent_injective
  ext i
  have he := congrArg (fun x : Sym (Option I) D => x.1.count (some i)) h
  simpa only [encode,Finsupp.count_toMultiset,pad_some] using he

variable [Fintype I]

instance fintype : Fintype (Index I D) := by
  classical
  exact Fintype.ofInjective (encode ∘ some) (encode_injective.comp (Option.some_injective _))

theorem card (I : Type*) [Fintype I] (D : ℕ) :
    Fintype.card (Index I D) + 1 ≤ (Fintype.card I + D).choose D := by
  classical
  have h := Fintype.card_le_of_injective _ (encode_injective (I := I) (D := D))
  rw [Fintype.card_option,Sym.card_sym_eq_choose,Fintype.card_option] at h
  rwa [show Fintype.card I + 1 + D - 1 = Fintype.card I + D by omega] at h

theorem bound {R : ℕ} (h : Fintype.card I ≤ R) (D : ℕ) :
    Fintype.card (Index I D) ≤ (R+D).choose D - 1 := by
  have hle := (card I D).trans (Nat.choose_le_choose D (Nat.add_le_add_right h _))
  omega

end Index

end WeightedCube.Jet

end

/-!
# A common representative space

Take coefficient vectors of the restricted iterate in its free variables.
Every positive jet of the full iterate belongs to their span. The bound
is independent of the number of pivot coordinates and of the precision.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I J K L : Type*} [Field L] {D : ℕ}

def column (p : I → MvPolynomial K L) (d : K →₀ ℕ) : I → L :=
  fun i => coeff d (p i)

def jetSpace (p : I → MvPolynomial K L) (D : ℕ) : Submodule L (I → L) :=
  Submodule.span L (Set.range fun a : Index K D => column p a.d)

theorem jetSpace_bound [Finite K] {R : ℕ} (h : Nat.card K ≤ R)
    (p : I → MvPolynomial K L) (D : ℕ) :
    Module.finrank L (jetSpace p D) ≤ (R+D).choose D - 1 := by
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at h
  exact (finrank_range_le_card (R := L) (fun a : Index K D => column p a.d)).trans
    (Index.bound h D)

theorem rename_mem (ρ : K → J) (hρ : Function.Injective ρ)
    (p : I → MvPolynomial K L) (a : Index J D) :
    column (fun i => rename ρ (p i)) a.d ∈ jetSpace p D := by
  by_cases h : ∃ b : K →₀ ℕ, b.mapDomain ρ = a.d
  · obtain ⟨b,hb⟩ := h
    have hn : b ≠ 0 := by
      intro he
      rw [he,Finsupp.mapDomain_zero] at hb
      exact a.ne hb.symm
    have hle : size b ≤ D := by rw [← size_map ρ b,hb]; exact a.le
    apply Submodule.subset_span
    refine ⟨⟨b,hn,hle⟩,?_⟩
    funext i
    change coeff b (p i) = coeff a.d (rename ρ (p i))
    rw [← hb,coeff_rename_mapDomain ρ hρ]
  · have he : column (fun i => rename ρ (p i)) a.d = 0 := by
      funext i
      exact coeff_rename_eq_zero ρ (p i) a.d (fun b hb => (h ⟨b,hb⟩).elim)
    rw [he]
    exact Submodule.zero_mem _

/-- A general positive-order functional based at the centered origin. -/
def functional [Fintype I] (a : Index I D → L) (p : MvPolynomial I L) : L :=
  ∑ b, a b * coeff b.d p

variable [Fintype I]

theorem functional_add (a : Index I D → L) (p q : MvPolynomial I L) :
    functional a (p+q) = functional a p + functional a q := by
  simp only [functional,coeff_add,mul_add,Finset.sum_add_distrib]

theorem functional_C_mul (a : Index I D → L) (x : L) (p : MvPolynomial I L) :
    functional a (C x * p) = x * functional a p := by
  simp only [functional,coeff_C_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

namespace Pivot

variable [DecidableEq I] [Fintype J] (P : Pivot I J L)

/-- The common space uses only the positive coefficients of the
restricted polynomial in the free variables. -/
def space (D : ℕ) : Submodule L (I → L) := jetSpace (P.iter P.freeStart D) D

theorem bound {R : ℕ} (h : Nat.card P.free ≤ R) (D : ℕ) :
    Module.finrank L (P.space D) ≤ (R+D).choose D - 1 :=
  jetSpace_bound h _ D

theorem column_mem (a : Index I D) : column (P.iter X D) a.d ∈ P.space D := by
  have he : column (P.iter X D) a.d =
      column (fun i => rename Subtype.val (P.iter P.freeStart D i)) a.d :=
    funext fun i => P.through_degree D i a.d a.le
  rw [he]
  exact rename_mem _ Subtype.val_injective _ _

theorem functional_mem (a : Index I D → L) :
    (fun i => functional a (P.iter X D i)) ∈ P.space D := by
  have he : (fun i => functional a (P.iter X D i)) =
      ∑ b, a b • column (P.iter X D) b.d := by
    funext i
    simp only [functional,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,column]
  rw [he]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (P.column_mem b)

/-- Whenever a correction is divisible by s inside the prescribed test
module, a bounded functional changes by s times an integral vector. -/
theorem represent {O : Subring L} {s : L} {B : Set (MvPolynomial I L)}
    (h : ∀ i, ∃ p ∈ B, P.iter X D i = X i + C s * p)
    (a : Index I D → L) (ha : ∀ p ∈ B, functional a p ∈ O) :
    ∃ z ∈ P.space D, ∃ δ : I → O, ∀ i, z i = functional a (X i) + s * (δ i : L) := by
  choose p hp he using h
  refine ⟨_,P.functional_mem a,fun i => ⟨functional a (p i),ha _ (hp i)⟩,?_⟩
  intro i
  rw [he,functional_add,functional_C_mul]

end Pivot

end WeightedCube.Jet

end

/-!
# Integral control of the contraction

A filtered family of integral tests is closed under products. The
coefficient of displacement exponent d in p(X+sZ) is the scaled Hasse
derivative s^|d| D^d p(X). If this coefficient is a test of degree at
most N-|d|, substituting tests of degree e at Z costs at most Ne for e
positive. This controls the quotient of each correction by s.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I J K L : Type*} [Field L] {O : Subring L}

structure Filtration (I : Type*) {L : Type*} [Field L] (O : Subring L) where
  layer : ℕ → Submodule O (MvPolynomial I L)
  mono : Monotone layer
  one : 1 ∈ layer 0
  mul : ∀ {a b p q}, p ∈ layer a → q ∈ layer b → p * q ∈ layer (a+b)

/-- Scaled Taylor series as an exact polynomial in displacement variables. -/
def taylor (s : L) : MvPolynomial I L →+* MvPolynomial I (MvPolynomial I L) :=
  eval₂Hom (C.comp C) (fun i => C (X i) + C (C s) * X i)

theorem taylor_subst (s : L) (u : I → MvPolynomial I L) (p : MvPolynomial I L) :
    eval₂Hom (RingHom.id _) u (taylor s p) =
      subst (fun i => X i + C s * u i) p := by
  unfold taylor
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,subst_C,RingHom.comp_apply,eval₂Hom_C]; rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',map_add,map_mul,
      eval₂Hom_C,eval₂Hom_C,eval₂Hom_X',subst_X]
    rfl

namespace Filtration

variable (B : Filtration I O) {a b N e : ℕ} {p q : MvPolynomial I L} {s : L}

theorem scale (x : O) (hp : p ∈ B.layer a) : C (x : L) * p ∈ B.layer a := by
  simpa only [Subring.smul_def,smul_eq_C_mul] using (B.layer a).smul_mem x hp

theorem pow (hp : p ∈ B.layer a) (n : ℕ) : p ^ n ∈ B.layer (n*a) := by
  induction n with
  | zero => rw [zero_mul,pow_zero]; exact B.one
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact B.mul ih hp

theorem prod (t : Finset K) (u : K → MvPolynomial I L) (m : K → ℕ)
    (hu : ∀ k, u k ∈ B.layer (m k)) : (∏ k ∈ t, u k) ∈ B.layer (∑ k ∈ t, m k) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact B.one
  | @insert k t hk ih =>
    rw [Finset.prod_insert hk,Finset.sum_insert hk]
    exact B.mul (hu k) ih

theorem powers {u : I → MvPolynomial I L} (hu : ∀ i, u i ∈ B.layer e)
    (d : I →₀ ℕ) :
    (d.prod fun i n => u i ^ n) ∈ B.layer (size d * e) := by
  rw [size,Finset.sum_mul]
  exact B.prod d.support (fun i => u i ^ d i) (fun i => d i * e)
    (fun i => B.pow (hu i) (d i))

/-- The scaled Hasse condition at level N. -/
def TaylorBound (s : L) (N : ℕ) (p : MvPolynomial I L) : Prop :=
  ∀ d ∈ (taylor s p).support,
    size d ≤ N ∧ coeff d (taylor s p) ∈ B.layer (N - size d)

theorem substitute {u : I → MvPolynomial I L} (hp : B.TaylorBound s N p)
    (hu : ∀ i, u i ∈ B.layer e) (he : 1 ≤ e) :
    subst (fun i => X i + C s * u i) p ∈ B.layer (N*e) := by
  rw [← taylor_subst,(taylor s p).as_sum,map_sum]
  apply Submodule.sum_mem
  intro d hd
  obtain ⟨hdn,hp'⟩ := hp d hd
  rw [eval₂Hom_monomial,RingHom.id_apply]
  apply B.mono _ (B.mul hp' (B.powers hu d))
  calc
    N - size d + size d * e ≤ (N - size d)*e + size d*e := by
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ he) _
    _ = N * e := by rw [← Nat.add_mul,Nat.sub_add_cancel hdn]

end Filtration

namespace Pivot

variable [DecidableEq I] [Fintype J]
    (P : Pivot I J L) (B : Filtration I O) {s : L} {N D M R : ℕ}

/-- The quotient by s is obtained explicitly at each iteration. -/
theorem iter_integral (hN : 1 ≤ N) (hf : ∀ j, B.TaylorBound s N (P.f j))
    (hV : ∀ i j, ∃ c : O, P.V i j = s * c.val) (D : ℕ) :
    ∃ u : I → MvPolynomial I L,
      (∀ i, u i ∈ B.layer (N^D)) ∧ (∀ i, P.iter X D i = X i + C s * u i) := by
  choose c hc using hV
  induction D with
  | zero =>
    refine ⟨fun _ => 0,fun _ => Submodule.zero_mem _,?_⟩
    intro i
    simp [iter]
  | succ D ih =>
    obtain ⟨u,hu,he⟩ := ih
    let w := fun i => X i + C s * u i
    let z := fun i => ∑ j, C (c i j).val * subst w (P.f j)
    have hm : ∀ j, subst w (P.f j) ∈ B.layer (N^(D+1)) := by
      intro j
      rw [pow_succ']
      exact B.substitute (hf j) hu (Nat.one_le_pow D N hN)
    have hz (i : I) : z i ∈ B.layer (N^(D+1)) :=
      Submodule.sum_mem _ fun j _ => B.scale _ (hm j)
    refine ⟨fun i => u i - z i,?_,?_⟩
    · intro i
      exact Submodule.sub_mem _ (B.mono (Nat.pow_le_pow_right hN (Nat.le_succ D))
        (hu i)) (hz i)
    · intro i
      have hmap : P.iter X D = w := funext he
      rw [iter,move,hmap]
      simp only [hc,map_mul,z,mul_sub,Finset.mul_sum,← mul_assoc]
      unfold w
      abel

variable [Fintype I]

/-- Finite-order representative theorem. The hypotheses are an invertible
pivot block as in Pivot, an inverse divisible by s, and the scaled Taylor
coefficient bounds on the defining equations. All bounded functionals use
one common space W. -/
theorem representatives (hN : 1 ≤ N) (hM : N^D ≤ M) (hR : Nat.card P.free ≤ R)
    (hf : ∀ j, B.TaylorBound s N (P.f j))
    (hV : ∀ i j, ∃ c : O, P.V i j = s * c.val) :
    ∃ W : Submodule L (I → L), Module.finrank L W ≤ (R+D).choose D - 1 ∧
      ∀ a : Index I D → L, (∀ p ∈ B.layer M, functional a p ∈ O) →
        ∃ z ∈ W, ∃ δ : I → O, ∀ i, z i = functional a (X i) + s * (δ i : L) := by
  obtain ⟨u,hu,he⟩ := P.iter_integral B hN hf hV D
  refine ⟨P.space D,P.bound hR D,?_⟩
  intro a ha
  exact P.represent (B := B.layer M) (s := s)
    (fun i => ⟨u i,B.mono hM (hu i),he i⟩) a ha

end Pivot

end WeightedCube.Jet

end

/-!
# The degree of a scaled polynomial Taylor coefficient

In two blocks of variables the degree of the coefficients and that of
the selected displacement monomial add up to at most the original degree.
This gives the exact loss of degree used by the filtered substitution.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I J L : Type*} [Field L] {m n : ℕ}
    {p q : MvPolynomial I (MvPolynomial I L)}

def Joint (n : ℕ) (p : MvPolynomial I (MvPolynomial I L)) : Prop :=
  ∀ d, coeff d p ≠ 0 → size d + (coeff d p).totalDegree ≤ n

namespace Joint

theorem mono (hp : Joint m p) (h : m ≤ n) : Joint n p :=
  fun d hd => (hp d hd).trans h

theorem constant {p : MvPolynomial I L} (hp : p.totalDegree ≤ n) :
    Joint n (C p) := by
  classical
  intro d
  rw [coeff_C]
  split
  · next h =>
      subst d
      rw [size_zero,zero_add]
      exact fun _ => hp
  · exact fun h => (h rfl).elim

theorem one : Joint 0 (1 : MvPolynomial I (MvPolynomial I L)) :=
  constant totalDegree_one.le

theorem variable_bound (i : I) : Joint 1 (X i : MvPolynomial I (MvPolynomial I L)) := by
  classical
  intro d
  rw [coeff_X']
  split
  · next h =>
      subst d
      simp
  · exact fun h => (h rfl).elim

theorem add (hp : Joint n p) (hq : Joint n q) : Joint n (p+q) := by
  intro d
  rw [coeff_add]
  by_cases h1 : coeff d p = 0
  · rw [h1,zero_add]; exact hq d
  by_cases h2 : coeff d q = 0
  · rw [h2,add_zero]; exact hp d
  intro _
  apply le_trans (Nat.add_le_add_left (totalDegree_add _ _) _)
  have ha := hp d h1
  have hb := hq d h2
  omega

theorem sum (t : Finset J) (f : J → MvPolynomial I (MvPolynomial I L))
    (hf : ∀ j ∈ t, Joint n (f j)) : Joint n (∑ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Joint]
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self ..)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem mul (hp : Joint m p) (hq : Joint n q) : Joint (m+n) (p*q) := by
  classical
  intro d
  rw [coeff_mul]
  let f := fun x : (I →₀ ℕ) × (I →₀ ℕ) => coeff x.1 p * coeff x.2 q
  have hbound (x) (hx : x ∈ Finset.antidiagonal d) (h : f x ≠ 0) :
      size d + totalDegree (f x) ≤ m+n := by
    have h1 := hp x.1 (left_ne_zero_of_mul h)
    have h2 := hq x.2 (right_ne_zero_of_mul h)
    rw [← Finset.mem_antidiagonal.mp hx,size_add]
    apply le_trans (Nat.add_le_add_left (totalDegree_mul _ _) _)
    omega
  intro h
  obtain ⟨x,hx,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hd : size d ≤ m+n := (Nat.le_add_right _ _).trans (hbound x hx hn)
  suffices hle : totalDegree (∑ x ∈ Finset.antidiagonal d, f x) ≤ m+n-size d by
    exact le_trans (Nat.add_le_add_left hle _) (Nat.add_sub_of_le hd).le
  apply totalDegree_finsetSum_le
  intro x hx
  by_cases he : f x = 0
  · simp [he]
  · have hb := hbound x hx he
    omega

theorem pow (hp : Joint n p) (a : ℕ) : Joint (a*n) (p^a) := by
  induction a with
  | zero => rw [zero_mul,pow_zero]; exact one
  | succ a ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul hp

theorem prod (t : Finset J) (f : J → MvPolynomial I (MvPolynomial I L))
    (e : J → ℕ) (hf : ∀ j, Joint (e j) (f j)) :
    Joint (∑ j ∈ t, e j) (∏ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact one
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj,Finset.prod_insert hj]
    exact (hf j).mul ih

end Joint

theorem taylor_joint (s : L) (p : MvPolynomial I L) :
    Joint p.totalDegree (taylor s p) := by
  have hatom (i : I) : Joint 1 (C (X i) + C (C s) * X i) := by
    apply Joint.add (Joint.constant (totalDegree_X _).le)
    simpa only [zero_add] using (Joint.constant (totalDegree_C s).le).mul
      (Joint.variable_bound i)
  rw [show taylor s p = taylor s (∑ d ∈ p.support, monomial d (coeff d p))
    from congrArg (taylor s) p.as_sum,map_sum]
  apply Joint.sum
  intro d hd
  rw [taylor,eval₂Hom_monomial,RingHom.comp_apply]
  have hprod := Joint.prod d.support
    (fun i => (C (X i) + C (C s) * X i) ^ d i) (fun i => d i)
    (fun i => by simpa only [Nat.mul_one] using (hatom i).pow (d i))
  apply ((Joint.constant (totalDegree_C (coeff d p)).le).mul hprod).mono
  rw [zero_add]
  exact le_totalDegree hd

theorem taylor_at_zero (s : L) (p : MvPolynomial I L) :
    MvPolynomial.map constantCoeff (taylor s p) = radial s p := by
  unfold taylor radial
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,RingHom.comp_apply,map_C,constantCoeff_C,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',eval₂Hom_X',map_add,map_C,
      constantCoeff_X,map_zero,zero_add,map_mul,map_C,constantCoeff_C,map_X]

theorem taylor_jac (s : L) (p : MvPolynomial I L) (i : I) :
    coeff 0 (coeff (Finsupp.single i 1) (taylor s p)) = s * jac p i := by
  change constantCoeff _ = _
  rw [← coeff_map,taylor_at_zero,radial_coeff,size_single,pow_one,mul_comm]
  rfl

variable {K : Type*} [Field K]

/-- Change the base field and center a scalar test in a single map. -/
def center (ι : K →+* L) (y : I → L) : MvPolynomial I K →+* MvPolynomial I L :=
  eval₂Hom (C.comp ι) (fun i => C (y i) + X i)

theorem center_const (ι : K →+* L) (y : I → L) (p : MvPolynomial I K) :
    coeff 0 (center ι y p) = eval₂Hom ι y p := by
  change constantCoeff _ = _
  unfold center
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,RingHom.comp_apply,constantCoeff_C,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',eval₂Hom_X',map_add,
      constantCoeff_C,constantCoeff_X,add_zero]

theorem center_taylor (ι : K →+* L) (y : I → L) (s : K) (p : MvPolynomial I K) :
    MvPolynomial.map (center ι y) (taylor s p) = taylor (ι s) (center ι y p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [center,taylor,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [center,taylor,eval₂Hom_X',eval₂Hom_C,RingHom.comp_apply,map_add,map_C,
      map_mul,map_X,add_assoc]

theorem center_taylor_coeff (ι : K →+* L) (y : I → L) (s : K)
    (p : MvPolynomial I K) (d : I →₀ ℕ) :
    coeff d (taylor (ι s) (center ι y p)) = center ι y (coeff d (taylor s p)) := by
  rw [← center_taylor,coeff_map]

end WeightedCube.Jet

end
