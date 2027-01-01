import FastLDMI.Blocking.Vectors
import FastLDMI.Blocking.Balance

/-!
Grade conservation for a single shell. The proofs use an integral
potential on positions, independently of the characteristic of the
input field. In particular the signed cofactor vector lives on just one
grade. The same argument applies to the table after adding a test row.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset
noncomputable section

variable {U V K : Type} [Field K] {D : ℤ} {f : U → ℤ} {A : Mat U K}
  {S T : Finset U} {m : U → U}

def centre (D : ℤ) (f : U → ℤ) (i : U) := 2 * f i - D

theorem paired_sum (h : Paired m S) (weights : U → ℤ)
    (eq : ∀ i ∈ S, weights i + weights (m i) = 0) : ∑ i ∈ S, weights i = 0 := by
  have e : ∑ i ∈ S, (weights i + weights (m i)) = 0 := sum_eq_zero eq
  rw [sum_add_distrib,sum_mate h weights] at e
  omega

theorem paired_centre (h : Paired m S) (eq : ∀ i ∈ S, f i + f (m i) = D) :
    ∑ i ∈ S, centre D f i = 0 := by
  apply paired_sum h
  intro i hi
  have e := eq _ hi
  unfold centre
  omega

theorem record_sum (h : Paired m S) (eq : ∀ i ∈ S, f i + f (m i) = D+1) :
    ∑ i ∈ S, centre D f i = (S.card:ℤ) := by
  have z := paired_centre h eq
  have e (i : U) : centre D f i = centre (D+1) f i + 1 := by unfold centre; omega
  simp [e,sum_add_distrib,z]

def Graded (A : Mat U K) (S : Finset U) (D : ℤ) (f : U → ℤ) :=
  ∀ i ∈ S, ∀ j ∈ S, Edge A i j → f i + f j = D

theorem Graded.mono (g : Graded A S D f) (h : T ⊆ S) : Graded A T D f :=
  fun _ hi _ hj => g _ (h hi) _ (h hj)

variable [DecidableEq U] [Fintype U]

theorem Graded.sum (g : Graded A S D f) (a : Alt A) (r : Reg A S) :
    ∑ i ∈ S, centre D f i = 0 := by
  obtain ⟨m,h⟩ := r.matching a
  exact paired_centre h.toPaired fun i hi => g i hi _ (h.mem hi) (h.edge hi)

theorem cof_ne (a : Alt A) {x : U} :
    cof A S x ≠ 0 ↔ x ∈ S ∧ Reg A (S.erase x) := by
  by_cases h : x ∈ S
  · simp [cof,del,h,regular_iff a,sign_ne_zero]
  simp [cof,del,h]

theorem Graded.exposed (g : Graded A S D f) (a : Alt A)
    {i : U} (h : cof A S i ≠ 0) : centre D f i = ∑ x ∈ S, centre D f x := by
  obtain ⟨hi,hr⟩ := (cof_ne a).mp h
  rw [← add_sum_erase _ _ hi,(g.mono (erase_subset _ _)).sum a hr,add_zero]

theorem Graded.cof_grade (g : Graded A S D f) (a : Alt A)
    {p n : ℤ} (mass : ∑ i ∈ S, centre D f i = 2*p-D+2*n)
    {i : U} (h : cof A S i ≠ 0) : f i = p+n := by
  have hz := g.exposed a h
  unfold centre at hz mass
  omega

theorem Graded.cof_support (g : Graded A S D f) (a : Alt A)
    {p n : ℤ} (mass : ∑ i ∈ S, centre D f i = 2*p-D+2*n) :
    Supp (S.filter (fun i => f i = p+n)) (cof A S) := by
  intro i hi
  by_contra e
  exact hi (mem_filter.mpr ⟨((cof_ne a).mp e).1,g.cof_grade a mass e⟩)

theorem output_support [Fintype V] {B : Mat V K} {rows : U → V → K}
    {C : Finset V} (g : Graded (pull B rows) S D f) (a : Alt B)
    {p n : ℤ} (mass : ∑ i ∈ S, centre D f i = 2*p-D+2*n)
    (h : ∀ i ∈ S, f i = p+n → Supp C (rows i)) :
    Supp C (out B rows S) := by
  exact mix_supp fun i hi e => h _ hi (g.cof_grade (pull_alt a _) mass e)

theorem Graded.success_count {o x : U} (a : Alt A)
    (g : Graded A (insert o (insert x S)) D f)
    (r : Reg A (insert o (insert x S)))
    (hx : x ∉ S) (ho : o ∉ insert x S)
    (pairs : Paired m S) (rec : ∀ i ∈ S, f i + f (m i) = D+1) :
    (S.card:ℤ) = 2 * (D - f x - f o) := by
  have sum := g.sum a r
  rw [sum_insert ho,sum_insert hx,record_sum pairs rec] at sum
  unfold centre at sum
  omega

end
end FastLDMI.Blocking
