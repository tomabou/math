import PfaffianRecognition.Tutte

/-!
# Edge marking by deletion

A marked sum is an ordinary combination of numerical determinants. No test
for nonsingularity is needed. At indicator points it returns one binary
equation, and at arbitrary points it is a weighted sum of the equations.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank BoundedRank.Algorithm

variable {n m : ℕ} {F : Type} {G : Graph n m} {σ τ : Perm n} {e f : Fin m}

section Form
variable [AddCommMonoid F]

def form (G : Graph n m) (u : Bits m) (a : F) (b : Fin m → F)
    (c : Fin m → Fin m → F) : F :=
  (if u none then ∑ e, ∑ f, if Cross G e f then c e f else 0 else 0) +
  ((if u (some none) then a else 0) + ∑ e, if orient u e then b e else 0)

private lemma cond_sum {ι : Type} (s : Finset ι) (p : Prop) [Decidable p]
    (b : ι → F) : (if p then ∑ i ∈ s, b i else 0) =
      ∑ i ∈ s, if p then b i else 0 := by
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero]

lemma form_sum (G : Graph n m) (u : Bits m) {ι : Type} (s : Finset ι)
    (a : ι → F) (b : ι → Fin m → F) (c : ι → Fin m → Fin m → F) :
    form G u (∑ i ∈ s, a i) (fun e => ∑ i ∈ s, b i e)
      (fun e f => ∑ i ∈ s, c i e f) = ∑ i ∈ s, form G u (a i) (b i) (c i) := by
  simp only [form, Finset.sum_add_distrib]
  congr 1
  · split
    · simp only [cond_sum]
      simp_rw [← Finset.sum_comm (s := s)]
    · simp
  · rw [cond_sum]
    simp only [cond_sum]
    rw [Finset.sum_comm (t := s)]

end Form

section
variable [Field F] [CharP F 2]

omit [CharP F 2] in
lemma form_scale (G : Graph n m) (u : Bits m) (k a : F) (b : Fin m → F)
    (c : Fin m → Fin m → F) :
    form G u (k*a) (fun e => k*b e) (fun e f => k*c e f) =
    k * form G u a b c := by
  simp only [form,mul_add,mul_ite,mul_zero,Finset.mul_sum]

lemma form_square (G : Graph n m) (u : Bits m) (a : F) (b : Fin m → F)
    (c : Fin m → Fin m → F) :
    form G u (a^2) (fun e => b e ^ 2) (fun e f => c e f ^ 2) =
    form G u a b c ^ 2 := by
  simp only [← frobenius_def 2,form,map_add,apply_ite (frobenius F 2),map_sum,map_zero]

def embed (F : Type) [Field F] [CharP F 2] : Bit →+* F :=
  ZMod.castHom (dvd_refl 2) F

lemma residual_form (G : Graph n m) (σ : Perm n) (u : Bits m) :
    embed F (residual G σ u) = form G u (1 : F) (fun e => if Uses G σ e then 1 else 0)
      (fun e f => if Uses G σ e ∧ Uses G σ f then 1 else 0) := by
  rw [residual_eq,form]
  simp only [digit, cr, map_add, map_sum,apply_ite (embed F), map_zero,
    map_one, ite_and, mul_ite, mul_one, mul_zero]
  congr 2
  apply Finset.sum_congr rfl
  intro e _
  split <;> split <;> rfl

/-- Setting a coordinate to zero. -/
def erase (e : Fin m) (x : Point m F) : Point m F := fun f => if f = e then 0 else x f

omit [CharP F 2] in
lemma weight_erase (h : Simple G) (p : Perfect G σ) (e : Fin m) (x : Point m F) :
    weight G σ (erase e x) = if Uses G σ e then 0 else weight G σ x := by
  split
  · rename_i a
    by_contra u
    exact (weight_ne h p _).mp u e a (if_pos rfl)
  · rename_i a
    exact weight_eq h p fun f b => if_neg fun eq : f = e => a (eq ▸ b)

def mark (G : Graph n m) (e : Fin m) (x : Point m F) : F :=
  (tutte G x).det + (tutte G (erase e x)).det

def markBoth (G : Graph n m) (e f : Fin m) (x : Point m F) : F :=
  mark G e x + mark G e (erase f x)

def bad (G : Graph n m) (u : Bits m) (x : Point m F) : F :=
  form G u (tutte G x).det (fun e => mark G e x) (fun e f => markBoth G e f x)

lemma mark_sum (h : Simple G) (e : Fin m) (x : Point m F) :
    mark G e x = ∑ σ ∈ matchings G, if Uses G σ e then weight G σ x else 0 := by
  rw [mark,det_tutte,det_tutte,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ a
  rw [weight_erase h (mem_matchings.mp a)]
  split <;> simp [CharTwo.add_self_eq_zero]

lemma markBoth_sum (h : Simple G) (e f : Fin m) (x : Point m F) :
    markBoth G e f x = ∑ σ ∈ matchings G,
      if Uses G σ e ∧ Uses G σ f then weight G σ x else 0 := by
  rw [markBoth,mark_sum h,mark_sum h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ a
  rw [weight_erase h (mem_matchings.mp a)]
  by_cases b : Uses G σ e <;> by_cases c : Uses G σ f <;>
    simp [b,c,CharTwo.add_self_eq_zero]

theorem bad_eq (h : Simple G) (u : Bits m) (x : Point m F) :
    bad G u x = ∑ σ ∈ matchings G, weight G σ x * embed F (residual G σ u) := by
  unfold bad
  simp only [det_tutte,mark_sum h,markBoth_sum h]
  rw [form_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [residual_form,← form_scale]
  simp only [mul_one,mul_ite,mul_zero]

theorem bad_mask (h : Simple G) (p : Perfect G σ) (u : Bits m) :
    bad G u (mask G σ : Point m F) = embed F (residual G σ u) := by
  classical
  rw [bad_eq h, Finset.sum_eq_single_of_mem σ (mem_matchings.mpr p)]
  · rw [weight_mask h p p, if_pos rfl, one_mul]
  · intro τ a ne
    rw [weight_mask h (mem_matchings.mp a) p, if_neg ne,zero_mul]

theorem bad_zero (h : Simple G) {u : Bits m} (p : Solves G u) (x : Point m F) :
    bad G u x = 0 := by
  rw [bad_eq h]
  exact Finset.sum_eq_zero fun σ a => by rw [p σ (mem_matchings.mp a),map_zero,mul_zero]

lemma bad_support (h : Simple G) {u : Bits m} {x : Point m F} (p : bad G u x ≠ 0) :
    ∃ σ, Perfect G σ ∧ weight G σ x ≠ 0 ∧ residual G σ u ≠ 0 := by
  rw [bad_eq h] at p
  obtain ⟨σ,a,b⟩ := Finset.exists_ne_zero_of_sum_ne_zero p
  exact ⟨σ, mem_matchings.mp a, left_ne_zero_of_mul b,
    (map_ne_zero_iff _ (embed F).injective).mp (right_ne_zero_of_mul b)⟩

end
end Pfaffian
