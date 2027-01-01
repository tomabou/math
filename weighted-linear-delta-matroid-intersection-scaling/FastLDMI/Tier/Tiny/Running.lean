import FastLDMI.Tier.Tiny.Roots

/-! # A sequential pass changing disjoint parts of one contact table -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Trial

structure Work (V K : Type) where
  output : Store V K
  links : Matrix V V K
  extra : Matrix V V K

structure Running (m : ℕ) (δ : ℤ) (Q : Book V K) (Y : Bin V K) (x : Store V K)
    (L : Polar.Change V K) (J : Finset V) (X B : Matrix V V K)
    (D : Finset V) (w : Work V K) (M : Polar.Change V K) (A : Matrix V V K) : Prop where
  unit : IsUnit A.det
  basis : Aligned x.m A
  rest : Confined (fun i => x.m i ∈ D) A
  coordinates : Grouped x.m M
  internal : Aligned x.m w.output.B
  links : w.links = Table.inBasis A X
  extra : w.extra = B * A⁻¹
  current : ∀ h, h ∈ D ∨ ¬(J ∩ area x.m h).Nonempty →
    Slice m δ Q Y (partOf x.m h) x w.output L M A

variable {δ : ℤ} {w w' : Work V K}

theorem start (f : Roots m δ P Q Y x L D J) (X B : Matrix V V K) :
    Running m δ Q Y x L J X B ∅ ⟨x,X,B⟩ L 1 := by
  refine ⟨by simp,Aligned.one _,confined_one _,?_,?_,?_,?_,?_⟩
  · intro i j; exact f.cache.block i j trivial trivial
  · intro i j k
    change x.B i j ≠ 0 at k
    exact (k (by rw [f.zero];rfl)).elim
  · simp [Table.inBasis]
  · simp
  intro h r
  exact f.untouched h (r.resolve_left (notMem_empty _))

theorem Running.skip (s : Running m δ Q Y x L J X B D w M A)
    (p : ¬(J ∩ area x.m h).Nonempty) :
    Running m δ Q Y x L J X B (insert h D) w M A := by
  refine ⟨s.unit,s.basis,s.rest.widen (fun _ t => mem_insert_of_mem t),
    s.coordinates,s.internal,s.links,s.extra,?_⟩
  rintro i (t|v)
  · rcases mem_insert.mp t with rfl|y
    · exact s.current i (.inr p)
    exact s.current i (.inl y)
  exact s.current i (.inr v)

theorem Running.outside (s : Running m δ Q Y x L J X B D w M A)
    (p : h ∉ D) :
    EqualOn (partOf x.m h) A 1 ∧ EqualOn (partOf x.m h) A⁻¹ 1 := by
  have d (i : V) (b : partOf x.m h i) : ¬x.m i ∈ D := by rwa [belongs.mp b]
  exact ⟨fun i j _ b => s.rest.column (d _ b) i,
    fun i j _ b => (confined_inv s.rest s.unit).column (d _ b) i⟩

theorem between_basis {g : V → V} (e : Aligned g A) (p : Between g X) :
    Between g (Table.inBasis A X) := by
  have w : diagonal g X = 0 := by
    ext i j; by_cases u : g i = g j
    · rw [diagonal_in u,p _ _ u]; rfl
    rw [diagonal_out u]; rfl
  intro i j u
  rw [← diagonal_in u (Table.inBasis A X),diagonal_change e,w]
  simp [Table.inBasis]

theorem Running.contact (s : Running m δ Q Y x L J X B D w M A)
    (p : Between x.m X) (h : V) :
    ∀ i j, partOf x.m h i → partOf x.m h j → w.links i j = 0 := by
  rw [s.links]
  exact fun _ _ a b => between_basis s.basis p _ _ ((belongs.mp a).trans (belongs.mp b).symm)

end
end FastLDMI.Tier.Tiny
