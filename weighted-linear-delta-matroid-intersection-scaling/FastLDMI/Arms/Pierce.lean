import FastLDMI.Arms.SurveyPad

/-! # Taking the two endpoints of one pair as probes -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t : Finset V} {i j p q : V}

omit [Fintype V] [DecidableEq V] in
theorem Binary.two (b : Binary h) (m : h q = h p) (n : q ≠ p)
    (e : h i = h p) : i = p ∨ i = q := by
  by_cases y : h i = i
  · by_cases z : h p = p
    · exact Or.inl (y.symm.trans (e.trans z))
    by_cases w : h q = q
    · exact Or.inr (y.symm.trans (e.trans (m.symm.trans w)))
    exact (n (b.arm_eq z w m)).elim
  by_cases z : h p = p
  · have w : h q ≠ q := fun r => n (r.symm.trans (m.trans z))
    exact Or.inr (b.arm_eq w y (e.trans m.symm))
  exact Or.inl (b.arm_eq z y e)

omit [Fintype V] in
theorem Binary.double (b : Binary h) (m : h q = h p) (n : q ≠ p) :
    Whole h {p,q} := by
  intro x y i e
  simp only [mem_insert,mem_singleton] at y ⊢
  exact b.two m n (e.trans (y.elim (fun z => congrArg h z) (fun z => (congrArg h z).trans m)))

theorem Clean.internal (c : Clean h B s) (k : p ∈ s) (m : h q = h p) :
    B p q = 0 := by
  by_cases z : q = p
  · subst q; exact c.alt.diag _
  by_contra bad
  have a : ({p,q} : Finset V) ⊆ s := insert_subset k (singleton_subset_iff.mpr (c.whole p k q m))
  exact (insert_ne_empty _ _) (c.none _ a (c.binary.double m z)
    ((reg_two c.alt).mpr bad))

theorem pierce (a : Alt B) (d : q ≠ p) (w : B p q = 0)
    (hp : p ∉ t) (hq : q ∉ t) (test : KernelTest B t (B p) (B q)) :
    Reg B ({p,q} ∪ t) := by
  intro z m
  let x := piece t z
  have u : z = x + z p • Star.unitVec K p + z q • Star.unitVec K q := by
    ext i
    by_cases e : i = p
    · subst i; simp [x,piece,hp,d]
    by_cases f : i = q
    · subst i; simp [x,piece,hq,d]
    by_cases n : i ∈ t
    · simp [x,piece,n,Ne.symm e,Ne.symm f]
    simp [x,piece,n,Ne.symm e,Ne.symm f,m.1 i (by simp [n,e,f])]
  have rows (i : V) (n : i ∈ ({p,q} : Finset V) ∪ t) :
      B i ⬝ᵥ x = z p * B p i + z q * B q i := by
    have l : B i ⬝ᵥ z = 0 := m.2 i n
    rw [u,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
      Star.dot_unit,Star.dot_unit,smul_eq_mul,smul_eq_mul,a.skew i p,a.skew i q] at l
    linear_combination l
  have w' : B q p = 0 := by rw [a.skew,w,neg_zero]
  obtain ⟨v,p₀,q₀⟩ := test x (z p) (z q) (piece_supp t z)
    (by rw [rows _ (by simp),a.diag,w']; ring)
    (by rw [rows _ (by simp),a.diag,w]; ring) (fun i n => rows _ (mem_union_right _ n))
  intro i
  rw [u,v,p₀,q₀,zero_smul,zero_smul,zero_add,zero_add]; rfl

theorem Clean.no_through (c : Clean h B s) (k : p ∈ s) (m : h q = h p) (d : q ≠ p) :
    ¬ hit h B (s \ {p,q}) (B p) (B q) := by
  rintro ⟨t,u,w,test⟩
  have y : ({p,q} : Finset V) ⊆ s := insert_subset k (singleton_subset_iff.mpr (c.whole p k q m))
  have a : p ∉ t := fun z => (mem_sdiff.mp (u z)).2 (by simp)
  have b : q ∉ t := fun z => (mem_sdiff.mp (u z)).2 (by simp)
  have l := c.none _ (union_subset y (u.trans sdiff_subset))
    ((c.binary.double m d).join w) (pierce c.alt d (c.internal k m) a b test)
  exact (insert_ne_empty _ _) (union_eq_empty.mp l).1

end FastLDMI.Arms
