import FastLDMI.Frontier.Choose
import FastLDMI.Rebuild.Covector

/-!
# Reading a physical boundary through mandatory coordinates

The matrix has a fixed reserve of auxiliary coordinates. Only the
coordinates in E are active. The equations at active auxiliaries are
homogeneous, and each admissible physical input has a unique lift.
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
    {A T R : Change V K} {P : Rep V K} {D J : Finset V} {E : Finset U}
    {a b i h : V} {u : U} {L W B M : Matrix V V K} {p q r : V → ℤ} {l : ℤ}
    {x y : H V → K} {t s : U → K}

abbrev Grid (V U K : Type) := Matrix (V ⊕ U) (V ⊕ U) K

variable {G G' : Grid V U K} {v w : V ⊕ U → K}

abbrev joined (x : H V → K) (t : U → K) := Sum.elim (pos x) t

def extract (G : Grid V U K) (v : V ⊕ U → K) :=
  Sum.elim (v ∘ inl) ((G *ᵥ v) ∘ inl)

structure Fits (G : Grid V U K) (E : Finset U) (x : H V → K) (t : U → K) : Prop where
  support : Supp E t
  phys : ∀ i, (G *ᵥ joined x t) (inl i) = mom x i
  aux : ∀ j ∈ E, (G *ᵥ joined x t) (inr j) = 0

structure Pull (G : Grid V U K) (E : Finset U) (A : Change V K) : Prop where
  iso : Iso A
  alt : Alt G
  solution : ∀ x, mom (A *ᵥ x) = 0 ↔ ∃ t, Fits G E x t
  unique : ∀ x t s, Fits G E x t → Fits G E x s → t = s

omit [DecidableEq U] [DecidableEq V] in
theorem joined_extract (G : Grid V U K) (v : V ⊕ U → K) :
    joined (extract G v) (v ∘ inr) = v := by
  funext j
  cases j <;> rfl

omit [DecidableEq U] [DecidableEq V] in
theorem extract_zero (G : Grid V U K) : extract G 0 = 0 := by
  simp only [extract,mulVec_zero]
  ext i; cases i <;> rfl

omit [DecidableEq U] [DecidableEq V] in
theorem Fits.extract (e : Fits G E x t) : extract G (joined x t) = x :=
  pos_mom rfl (funext e.phys)

omit [DecidableEq U] [DecidableEq V] in
theorem Fits.zero (G : Grid V U K) (E : Finset U) : Fits G E 0 0 := by
  have j : joined (0 : H V → K) (0 : U → K) = 0 := by ext i; cases i <;> rfl
  refine ⟨fun _ _ => rfl,fun _ => ?_,fun _ _ => ?_⟩ <;> rw [j,mulVec_zero] <;> rfl

omit [DecidableEq U] [DecidableEq V] in
theorem Fits.scale (e : Fits G E x t) (c : K) : Fits G E (c • x) (c • t) := by
  have j : joined (c • x) (c • t) = c • joined x t := by ext i; cases i <;> rfl
  refine ⟨fun i n => by simp [e.support i n],fun i => ?_,fun i h => ?_⟩
  · rw [j,mulVec_smul,Pi.smul_apply,e.phys]; rfl
  · rw [j,mulVec_smul,Pi.smul_apply,e.aux i h,smul_zero]

omit [DecidableEq U] in
theorem Fits.null (e : Fits G E x t) (o : On (graph D 0) x) :
    Null G (D.disjSum E) (joined x t) := by
  obtain ⟨p,m⟩ := coord_on.mp o
  constructor
  · rintro (i|j) n
    · exact p _ (by simpa using n)
    · exact e.support _ (by simpa using n)
  · rintro (i|j) n
    · exact (e.phys _).trans (m _ (by simpa using n))
    · exact e.aux _ (by simpa using n)

omit [DecidableEq U] in
theorem null_extract (n : Null G (D.disjSum E) v) :
    Fits G E (extract G v) (v ∘ inr) ∧ On (graph D 0) (extract G v) := by
  refine ⟨⟨fun j h => n.1 (inr j) (by simpa using h),fun i => ?_,fun i h => ?_⟩,
    coord_on.mpr ⟨fun j h => n.1 (inl j) (by simpa using h),
      fun j h => n.2 (inl j) (by simpa using h)⟩⟩
  · rw [joined_extract]; rfl
  · rw [joined_extract]; exact n.2 _ (by simpa using h)

omit [DecidableEq U] in
theorem Pull.injective (c : Pull G E A) (e : Fits G E x t) (f : Fits G E y s)
    (h : x = y) : joined x t = joined y s := by
  subst y
  rw [c.unique _ _ _ e f]

omit [DecidableEq U] in
theorem Pull.nonzero (c : Pull G E A) (n : Null G (D.disjSum E) v) (d : v ≠ 0) :
    extract G v ≠ 0 := by
  intro z
  have e := c.injective (null_extract n).1 (Fits.zero G E) z
  rw [joined_extract] at e
  exact d (e.trans (by ext j; cases j <;> rfl))

end
end FastLDMI.Polar.Frontier
