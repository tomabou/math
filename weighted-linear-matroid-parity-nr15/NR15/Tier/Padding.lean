import NR15.Tier.Perturb

/-!
Preserve a strict order on a fixed subcube. The extension puts all
labels with exactly the prescribed extra pairs first. The construction
is used only for proving an upper bound on supports.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open Active Incidence Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I]

structure Padding (I J : Type) where
  f : I → J
  fixed : Label J
  inj : Function.Injective f
  disj : ∀ i, f i ∉ fixed

namespace Padding
variable (p : Padding I J)

def lift (x : Label I) : Label J := p.fixed ∪ x.image p.f

def pull (y : Label J) : Label I := univ.filter (fun i => p.f i ∈ y)

omit [DecidableEq I] [Fintype I] in
theorem mem_lift (x : Label I) (i : I) : p.f i ∈ p.lift x ↔ i ∈ x := by
  simp [lift,p.disj,p.inj.eq_iff]

omit [DecidableEq I] in
theorem mem_pull (y : Label J) (i : I) : i ∈ p.pull y ↔ p.f i ∈ y := by simp [pull]

omit [DecidableEq I] in
theorem pull_lift (x : Label I) : p.pull (p.lift x) = x := by
  ext i
  rw [mem_pull,mem_lift]

theorem modular_pull {k : Label I → ℤ} (h : Modular k) : Modular (k ∘ p.pull) := by
  intro j x y hx hy
  simp only [Function.comp_apply]
  by_cases c : j ∈ Set.range p.f
  · obtain ⟨i,rfl⟩ := c
    have e (u : Label J) : p.pull (insert (p.f i) u) = insert i (p.pull u) := by
      ext a
      simp [mem_pull,p.inj.eq_iff]
    rw [e,e]
    exact h i _ _ (mt (p.mem_pull _ _).mp hx) (mt (p.mem_pull _ _).mp hy)
  · have e (u : Label J) : p.pull (insert j u) = p.pull u := by
      ext i
      have n : p.f i ≠ j := fun t => c ⟨i,t⟩
      simp [mem_pull,n]
    rw [e,e,add_comm]

omit [DecidableEq I] in
theorem card_pull (y : Label J) : (p.pull y).card ≤ y.card := by
  rw [← card_image_of_injective _ p.inj]
  apply card_le_card
  rintro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (p.mem_pull y j).mp hj

theorem pull_covers (x : Label I) (y : Label J) (h : (p.lift x \ y).card ≤ 1) :
    (x \ p.pull y).card ≤ 1 := by
  rw [← card_image_of_injective _ p.inj]
  refine le_trans (card_le_card ?_) h
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_sdiff.mpr ⟨(p.mem_lift _ _).mpr (mem_sdiff.mp hi).1,
    mt (p.mem_pull y i).mpr (mem_sdiff.mp hi).2⟩

variable [Fintype J]
open scoped Classical

def rest := univ.filter (fun j : J => j ∉ Set.range p.f)

def penalty (a : ℤ) (x : Label J) (j : J) := if bits x j = bits p.fixed j then (0 : ℤ) else a

def adjusted (k : Label I → ℤ) (a : ℤ) (x : Label J) :=
  k (p.pull x) + ∑ j ∈ p.rest, p.penalty a x j

theorem adjusted_modular {k : Label I → ℤ} (h : Modular k) (a : ℤ) :
    Modular (p.adjusted k a) := by
  intro i x y hx hy
  have s := p.modular_pull h i x y hx hy
  simp only [Function.comp_apply] at s
  have r : (∑ j ∈ p.rest, p.penalty a x j) + (∑ j ∈ p.rest, p.penalty a (insert i y) j) =
      (∑ j ∈ p.rest, p.penalty a y j) + (∑ j ∈ p.rest, p.penalty a (insert i x) j) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases e : j = i
    · subst j
      simp [penalty,bits,hx,hy]
    · simp [penalty,bits,e,add_comm]
  unfold adjusted
  omega

omit [DecidableEq I] in
theorem rest_lift (x : Label I) (j : J) (hj : j ∈ p.rest) :
    bits (p.lift x) j = bits p.fixed j := by
  have t : j ∉ x.image p.f := by
    rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hj).2 ⟨i,rfl⟩
  simp [bits,lift,t]

omit [DecidableEq I] in
theorem adjusted_lift (k : Label I → ℤ) (a : ℤ) (x : Label I) :
    p.adjusted k a (p.lift x) = k x := by
  rw [adjusted,pull_lift,sum_eq_zero (fun i hi => by simp [penalty,p.rest_lift _ _ hi]), add_zero]

omit [DecidableEq I] in
theorem adjusted_miss (k : Label I → ℤ) {a : ℤ} (n : 0 ≤ a) (y : Label J)
    (miss : p.lift (p.pull y) ≠ y) : k (p.pull y) + a ≤ p.adjusted k a y := by
  obtain ⟨j,m⟩ := Function.ne_iff.mp (bits_inj.ne miss)
  have u : j ∈ p.rest := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rintro ⟨i,rfl⟩
    exact m (by simp [bits,mem_lift,mem_pull])
  have f : bits y j ≠ bits p.fixed j := fun e => m ((p.rest_lift _ _ u).trans e.symm)
  have l : p.penalty a y j ≤ ∑ i ∈ p.rest, p.penalty a y i :=
    single_le_sum (f := p.penalty a y) (fun i _ => by unfold penalty; split <;> omega) u
  rw [penalty,ite_eq_right f] at l
  exact add_le_add_right l _

theorem first {k : Label I → ℤ} (h : Price k) :
    ∃ price, Price price ∧ ∀ x y, price y < price (p.lift x) →
      ∃ z, k z < k x ∧ y = p.lift z := by
  obtain ⟨u,_,mn⟩ := exists_min_image univ k univ_nonempty
  obtain ⟨v,_,mx⟩ := exists_max_image univ k univ_nonempty
  let t := k v - k u + 1
  obtain ⟨w,g,ord⟩ := strict_refinement (p.adjusted_modular h.add t)
  refine ⟨w,g,?_⟩
  intro x y e
  have l := ord _ _ e
  rw [adjusted_lift] at l
  have eq : p.lift (p.pull y) = y := by
    by_contra n
    have m := mn (p.pull y) (mem_univ _)
    have b := mx x (mem_univ _)
    have q := mn v (mem_univ _)
    have u := p.adjusted_miss k (a := t) (by unfold t; omega) y n
    unfold t at *
    omega
  rw [← eq,adjusted_lift] at l
  refine ⟨p.pull y,l.lt_of_ne ?_,eq.symm⟩
  intro same
  exact e.ne (congrArg w (eq.symm.trans (congrArg p.lift (h.strict same))))

end Padding
end NR15.Tier.Exterior
