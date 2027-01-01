import PfaffianRecognition.Graph
import Algorithm

/-!
# The numerical Tutte determinant in characteristic two

Pair a permutation with its inverse. Only the involutions using edges
survive. Evaluation on the edge indicator of any matching isolates its
term, including in the zero-dimensional case.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank BoundedRank.Algorithm

variable {n m : ℕ} {F : Type} [Field F] {G : Graph n m}
  {σ τ : Perm n} {e f : Fin m} {i j : Fin n}

/-- The two symmetric nonzero entries of one variable's coefficient. -/
def edge (G : Graph n m) (e : Fin m) : Mat n n F :=
  Matrix.of fun i j => if Joins G e i j then 1 else 0

def input (G : Graph n m) : Input n n m F := (0, edge G)

def tutte (G : Graph n m) (x : Point m F) : Mat n n F := atVal (input G) x

lemma tutte_sum (G : Graph n m) (x : Point m F) :
    tutte G x = ∑ e, x e • edge G e := zero_add _

lemma tutte_apply (G : Graph n m) (x : Point m F) (i j : Fin n) :
    tutte G x i j = ∑ e, if Joins G e i j then x e else 0 := by
  simp [tutte_sum, Matrix.sum_apply, edge, mul_ite]

lemma tutte_of_joins (h : Simple G) (x : Point m F) (a : Joins G e i j) :
    tutte G x i j = x e := by
  rw [tutte_apply, Finset.sum_eq_single e]
  · exact if_pos a
  · exact fun f _ ne => if_neg fun b => ne (b.unique a h)
  · simp

lemma tutte_of_absent (G : Graph n m) (x : Point m F) (a : ¬∃ e, Joins G e i j) :
    tutte G x i j = 0 := by
  rw [tutte_apply]
  exact Finset.sum_eq_zero fun e _ => if_neg fun b => a ⟨e,b⟩

lemma tutte_diag (h : Simple G) (x : Point m F) (i : Fin n) :
    tutte G x i i = 0 :=
  tutte_of_absent _ _ fun ⟨_,a⟩ => (a.ne h) rfl

lemma tutte_symm (G : Graph n m) (x : Point m F) (i j : Fin n) :
    tutte G x i j = tutte G x j i := by
  rw [tutte_apply,tutte_apply]
  exact Finset.sum_congr rfl fun _ _ =>
    if_congr ⟨Joins.symm, Joins.symm⟩ rfl rfl

lemma tutte_add (G : Graph n m) (x y : Point m F) :
    tutte G (x+y) = tutte G x + tutte G y := by
  simp only [tutte_sum,Pi.add_apply,add_smul,Finset.sum_add_distrib]

def weight (G : Graph n m) (σ : Perm n) (x : Point m F) : F :=
  ∏ i, tutte G x i (σ i)

def matchings (G : Graph n m) : Finset (Perm n) := by
  classical
  exact Finset.univ.filter (Perfect G)

@[simp] lemma mem_matchings : σ ∈ matchings G ↔ Perfect G σ := by
  classical
  simp [matchings]

lemma weight_inv (G : Graph n m) (σ : Perm n) (x : Point m F) :
    weight G σ x = weight G σ⁻¹ x := by
  apply Fintype.prod_equiv σ
  intro i
  rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, tutte_symm]

lemma weight_eq (h : Simple G) (p : Perfect G σ) {x y : Point m F}
    (a : ∀ e, Uses G σ e → x e = y e) : weight G σ x = weight G σ y := by
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨e,b⟩ := p.2 i
  rw [tutte_of_joins h x b, tutte_of_joins h y b, a e (p.used b)]

lemma weight_ne (h : Simple G) (p : Perfect G σ) (x : Point m F) :
    weight G σ x ≠ 0 ↔ ∀ e, Uses G σ e → x e ≠ 0 := by
  rw [weight, Finset.prod_ne_zero_iff]
  constructor
  · intro a e u
    have b := a (G e).1 (Finset.mem_univ _)
    rw [show σ (G e).1 = (G e).2 from u,
        tutte_of_joins h x (show Joins G e (G e).1 (G e).2 from Or.inl rfl)] at b
    exact b
  · intro a i _
    obtain ⟨e,b⟩ := p.2 i
    rw [tutte_of_joins h x b]
    exact a e (p.used b)

def mask (G : Graph n m) (σ : Perm n) : Point m F :=
  fun e => if Uses G σ e then 1 else 0

lemma weight_mask (h : Simple G) (p : Perfect G σ) (q : Perfect G τ) :
    weight G σ (mask G τ : Point m F) = if σ = τ then 1 else 0 := by
  classical
  split
  · subst τ
    apply Finset.prod_eq_one
    intro i _
    obtain ⟨e,b⟩ := p.2 i
    rw [tutte_of_joins h (mask G σ) b,mask, if_pos (p.used b)]
  · rename_i ne
    by_contra a
    apply ne
    exact p.eq_of_subset q fun e u => by
      have t := (weight_ne h p _).mp a e u
      simpa [mask] using t

variable [CharP F 2]

private lemma sign_trivial (σ : Perm n) :
    ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t <;> simp [t,CharTwo.neg_eq]

/-- Numerical identity at every point, including singular points. -/
theorem det_tutte (G : Graph n m) (x : Point m F) :
    (tutte G x).det = ∑ σ ∈ matchings G, weight G σ x := by
  classical
  have h : (tutte G x).det = ∑ σ : Perm n, weight G σ x := by
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    rw [sign_trivial,one_mul]
    exact Finset.prod_congr rfl fun i _ => tutte_symm G x (σ i) i
  rw [h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Perm n => σ⁻¹ = σ)]
  have z : ∑ σ : Perm n with ¬σ⁻¹ = σ, weight G σ x = 0 := by
    refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
    · intro σ _
      rw [← weight_inv, CharTwo.add_self_eq_zero]
    · exact fun _ a _ => (Finset.mem_filter.mp a).2
    · intro σ a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [inv_inv,eq_comm]
        exact (Finset.mem_filter.mp a).2⟩
    · exact fun σ _ => inv_inv σ
  rw [z,add_zero]
  symm
  apply Finset.sum_subset
  · exact fun σ a => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_matchings.mp a).1⟩
  · intro σ a b
    have c : ¬∀ i, ∃ e, Joins G e i (σ i) := fun j =>
      b (mem_matchings.mpr ⟨(Finset.mem_filter.mp a).2,j⟩)
    obtain ⟨i,u⟩ := not_forall.mp c
    exact Finset.prod_eq_zero (Finset.mem_univ i) (tutte_of_absent G x u)

theorem det_mask (h : Simple G) (p : Perfect G σ) :
    (tutte G (mask G σ : Point m F)).det = 1 := by
  classical
  rw [det_tutte, Finset.sum_eq_single_of_mem σ (mem_matchings.mpr p)]
  · rw [weight_mask h p p, if_pos rfl]
  · intro τ t ne
    rw [weight_mask h (mem_matchings.mp t) p, if_neg ne]

end Pfaffian
