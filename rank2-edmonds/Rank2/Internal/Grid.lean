import Rank2.Internal.Universal
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-! A finite grid lemma with individual degree bounds, valid when the
base field is finite.  No random choices or point-counting assumptions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Polynomial Pencil
variable {m n r d : ℕ} {K L : Type} [Field K] [Field L]
    {p q : Pol m K} {i : Fin m}

def slice (f : K →+* L) (i : Fin m) (x : Fin m → L) : Pol m K →+* L[X] :=
  MvPolynomial.eval₂Hom (C.comp f) (Function.update (C ∘ x) i X)

theorem eval_slice (f : K →+* L) (i : Fin m) (x : Fin m → L) (p : Pol m K) (a : L) :
    eval a (slice f i x p) = MvPolynomial.eval₂Hom f (Function.update x i a) p := by
  have e : (evalRingHom a).comp (slice f i x) = MvPolynomial.eval₂Hom f (Function.update x i a) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [slice]
    · intro j
      by_cases he : j = i <;> simp [slice,he]
  exact DFunLike.congr_fun e p

def Bdeg (i : Fin m) (p : Pol m K) (n : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (f : K →+* L) (x : Fin m → L), (slice f i x p).natDegree ≤ n

namespace Bdeg

theorem mono (h : Bdeg i p n) (hn : n ≤ r) : Bdeg i p r :=
  fun _ _ f x => (h _ f x).trans hn

theorem const (i : Fin m) (a : K) : Bdeg i (MvPolynomial.C a) n := by
  intro L _ f x
  simp [slice]

theorem zero (i : Fin m) : Bdeg i (0 : Pol m K) n := by
  intro L _ f x
  simp

theorem one (i : Fin m) : Bdeg i (1 : Pol m K) n := by
  intro L _ f x
  simp

theorem coord (i j : Fin m) :
    Bdeg i (MvPolynomial.X j : Pol m K) (if j = i then 1 else 0) := by
  intro L _ f x
  by_cases e : j = i <;> simp [slice,e]

theorem add (h : Bdeg i p n) (k : Bdeg i q n) : Bdeg i (p+q) n := by
  intro L _ f x
  rw [map_add]
  exact (natDegree_add_le _ _).trans (max_le (h _ f x) (k _ f x))

theorem sub (h : Bdeg i p n) (k : Bdeg i q n) : Bdeg i (p-q) n := by
  intro L _ f x
  rw [map_sub]
  exact (natDegree_sub_le _ _).trans (max_le (h _ f x) (k _ f x))

theorem mul (h : Bdeg i p n) (k : Bdeg i q r) : Bdeg i (p*q) (n+r) := by
  intro L _ f x
  rw [map_mul]
  exact (natDegree_mul_le).trans (Nat.add_le_add (h _ f x) (k _ f x))

theorem sum {I : Type} (s : Finset I) {p : I → Pol m K}
    (h : ∀ j ∈ s, Bdeg i (p j) n) : Bdeg i (∑ j ∈ s, p j) n := by
  intro L _ f x
  rw [map_sum]
  exact natDegree_sum_le_of_forall_le _ _ (fun j hj => h _ hj _ f x)

theorem prod {I : Type} (s : Finset I) {p : I → Pol m K} {b : I → ℕ}
    (h : ∀ j ∈ s, Bdeg i (p j) (b j)) :
    Bdeg i (∏ j ∈ s, p j) (∑ j ∈ s, b j) := by
  intro L _ f x
  rw [map_prod]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun j hj => h _ hj _ f x))

theorem specialize (h : Bdeg i p n) (z : Fin d → K) (hz : Function.Injective z) (hn : n < d)
    (f : K →+* L) (x : Fin m → L) (hx : MvPolynomial.eval₂Hom f x p ≠ 0) :
    ∃ j : Fin d, MvPolynomial.eval₂Hom f (Function.update x i (f (z j))) p ≠ 0 := by
  by_contra! hh
  have e : slice f i x p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f.injective.comp hz)
    · intro j; rw [eval_slice]; exact hh j
    · rw [Fintype.card_fin]; exact lt_of_le_of_lt (h _ f x) hn
  have hd := eval_slice f i x p (x i)
  rw [e,eval_zero,Function.update_eq_self] at hd
  exact hx hd.symm

end Bdeg

theorem grid_eval_ne (p : Pol m K) (hp : p ≠ 0) {z : Fin d → K} (hz : Function.Injective z)
    (hd : n < d) (h : ∀ i, Bdeg i p n) :
    ∃ c : Fin m → Fin d, MvPolynomial.eval (z ∘ c) p ≠ 0 := by
  let F := FunctionField m K
  let f := liftHom m K
  let g : Pol m K →+* F := algebraMap (Pol m K) _
  have h0 : ∃ x : Fin m → F, MvPolynomial.eval₂Hom f x p ≠ 0 := by
    refine ⟨g ∘ MvPolynomial.X,?_⟩
    have e : MvPolynomial.eval₂Hom f (g ∘ MvPolynomial.X) = g := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [f,liftHom,g,FunctionField,F]
      · intro i; simp
    rw [e]
    exact fun he => hp (IsFractionRing.injective _ _ (he.trans (map_zero g).symm))
  have aux (s : Finset (Fin m)) :
      ∃ x : Fin m → F, MvPolynomial.eval₂Hom f x p ≠ 0 ∧ ∀ i ∈ s, ∃ j, x i = f (z j) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := h0
      exact ⟨x,hx,by simp⟩
    | insert i s hi ih =>
      obtain ⟨x,hx,he⟩ := ih
      obtain ⟨j,hj⟩ := (h i).specialize _ hz hd f x hx
      refine ⟨_,hj,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with e | hk
      · subst k; exact ⟨j,Function.update_self ..⟩
      · rw [Function.update_of_ne (show k ≠ i by intro hki; subst k; exact hi hk)]
        exact he _ hk
  obtain ⟨x,hx,hc⟩ := aux Finset.univ
  choose c he using (fun i => hc i (Finset.mem_univ _))
  have e : f.comp (MvPolynomial.eval (z ∘ c)) = MvPolynomial.eval₂Hom f x := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [he]
  refine ⟨c,fun hc => hx ?_⟩
  rw [← e,RingHom.comp_apply,hc,map_zero]

end Rank2.Internal
