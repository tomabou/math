import FastLDMI.DTree.Attach

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

/-! # From the compressed successful trial to a regular projection

For a consumed singleton only the position may be nonzero. Omitting
those positions gives a vector in the former, unconsumed plane.
-/

variable {Q R : Rep V K} {D : Finset V}

def vacantPos (D : Finset V) (x : H V → K) (i : V) := if i ∈ D then 0 else pos x i

def Switch (D : Finset V) (Q R : Rep V K) :=
  ∀ x, On R x → (∀ i ∈ D, mom x i = 0) ∧ On Q (Sum.elim (vacantPos D x) (mom x))

def inflate (l : Bool → V) (u : Bool → K) := ∑ i, u i • Star.unitVec K (l i)

omit [Fintype V] in
theorem decompose {l : Bool → V} (b : Function.Injective l)
    (x : H V → K) :
    pos x = vacantPos (univ.image l) x + inflate l (pos x ∘ l) := by
  funext i
  by_cases e : i ∈ univ.image l
  · obtain ⟨j,_,rfl⟩ := mem_image.mp e
    cases j <;> simp [inflate,vacantPos,Star.unitVec,b.eq_iff]
  have p (j : Bool) : i ≠ l j := fun v => e (mem_image.mpr ⟨j,mem_univ _,v.symm⟩)
  simp [inflate,vacantPos,Star.unitVec,p]

theorem apply_inflate (B : Matrix V V K) (l : Bool → V) (u : Bool → K) (j : V) :
    (B *ᵥ inflate l u) j = ∑ i, B j (l i) * u i := by
  rw [mulVec,inflate]
  simp only [dotProduct_sum,dotProduct_smul,Star.dot_unit,smul_eq_mul,mul_comm]

theorem system {l : Bool → V} (a : Alt B) {u : Bool → K} {x : H V → K} {y : V → K}
    (p : pos x = y + inflate l u) (q : mom x = -(B *ᵥ pos x))
    (o : ∀ i, mom x (l i) = 0) :
    (-(B.submatrix l l)) *ᵥ u + (-(B.submatrix l id)) *ᵥ y = 0 ∧
      flow (-(B.submatrix l id)) B u y = Sum.elim y (mom x) := by
  have r : mom x = -(B *ᵥ y + B *ᵥ inflate l u) := by rw [q,p,mulVec_add]
  constructor
  · rw [neg_mulVec,neg_mulVec,add_comm,← neg_add]
    funext i
    have c := o i
    rw [r,Pi.neg_apply,Pi.add_apply,apply_inflate] at c
    exact c
  have e : (-(B.submatrix l id))ᵀ *ᵥ u = B *ᵥ inflate l u := by
    funext i
    rw [apply_inflate]
    unfold mulVec dotProduct
    apply sum_congr rfl
    intro j _
    exact congrArg (· * u j) (a.skew i (l j)).symm
  rw [flow,e,r,sub_eq_add_neg,neg_add,add_comm]

theorem shown (h : Plane R) (p : ∀ x, On R x → mom x = -(B *ᵥ pos x) → pos x = 0) :
    Shows (slide B * R) ∅ := by
  rw [shows_iff]
  intro w d
  rw [mom_eq,← mulVec_mulVec,(Frontier.slide_part ..).2,add_comm] at d
  have q := eq_neg_of_add_eq_zero_left d
  have r := p _ ⟨w,rfl⟩ q
  rw [r,mulVec_zero,neg_zero] at q
  exact h.inj (by rw [mulVec_zero]; exact pos_mom r q)

theorem closed {l : Bool → V} (a : Alt B) (b : Function.Injective l)
    (h : Plane R) (o : Switch (univ.image l) Q R)
    (y : Clear (-(B.submatrix l l)) (-(B.submatrix l id)) B Q) :
    Shows (slide B * R) ∅ := by
  apply shown h
  intro x q r
  obtain ⟨v,w⟩ := o x q
  have g := decompose b x
  obtain ⟨e,k⟩ := system a g r (fun i => v _ (mem_image_of_mem _ (mem_univ i)))
  obtain ⟨c,d⟩ := y _ _ e (k.symm ▸ w)
  rw [g,c,d]
  simp [inflate]

theorem idle (h : Plane R) (o : Switch ∅ Q R) (y : Clear (bar 1) (0 : Matrix Bool V K) B Q) :
    Shows (slide B * R) ∅ := by
  apply shown h
  intro x q r
  have k : flow (0 : Matrix Bool V K) B 0 (pos x) = Sum.elim (vacantPos ∅ x) (mom x) := by
    have v : vacantPos ∅ x = pos x := by ext; simp [vacantPos]
    simp [flow,v,r]
  exact (y 0 _ (by simp) (k.symm ▸ (o x q).2)).2

theorem finish {B : Matrix (Axes T I) (Axes T I) K} {x : Ends T}
    {Q R : Rep (Axes T I) K} (s : Seat A c U p w P u₀.toBed M) (ok : admissible s x)
    (a : Alt B) (h : Plane R) (o : Switch (terms I (chosen x)) Q R)
    (d : Clear (edge x B) (rows x B) B Q) :
    Shows (slide B * R) ∅ := by
  rcases x with _|⟨i,j⟩
  · exact idle h (by simpa [chosen,terms] using o) d
  have l : Function.Injective ((inl : T → Axes T I) ∘ names i j) :=
    Sum.inl_injective.comp (inj ok.1)
  apply closed a l h _ d
  rw [← image_image,names_set]
  exact o

end Root

end
end FastLDMI.DTree
