import NR15.Root.VaultPlacePay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}
open DNS.Spine Fieldwork
variable {h : I → I} {f g : Mem ℕ} {c : Mem Bool} {v : Seed F} {j₀ : ℕ}

theorem dark_cover (g : Graded K χ Bool.not) (S : Finset I) :
    Covered K S (dark χ S) := by
  intro i a j b p q
  simp [dark,a,b] at p q
  by_contra h
  simpa [p,q] using g i j h

def Paint (e : I → ℕ) (χ : I → Bool) (T : Finset I) (c : Mem Bool) :=
  ∀ i ∈ T, c (e i) = χ i

def Names (e : I → ℕ) (h : I → I) (T : Finset I) (g : Mem ℕ) :=
  ∀ i ∈ T, g (e i) = e (h i)

theorem Pointed.picked (p : Pointed e T t) (u : Paint e χ T c) :
    Pointed e (dark χ T) (Spine.picked t c) := by
  refine ⟨p.1.mono (filter_subset ..),?_⟩
  have q : (dark χ T).image e = (T.image e).filter (fun k => c k = true) := by
    ext a
    constructor
    · intro m
      obtain ⟨i,y,rfl⟩ := mem_image.mp m
      obtain ⟨h,g⟩ := mem_filter.mp y
      exact mem_filter.mpr ⟨mem_image_of_mem _ h,(u _ h).trans g⟩
    intro m
    obtain ⟨w,y⟩ := mem_filter.mp m
    obtain ⟨i,h,rfl⟩ := mem_image.mp w
    exact mem_image_of_mem _ (mem_filter.mpr ⟨h,(u _ h).symm.trans y⟩)
  rw [q]
  exact Chain.take_lists p.2 c

def pad (s : Stack) : Stack := (s.1+1,s.2)

theorem Visible.contains (d : Visible D e K S) (u : U ⊆ S) (v : T ⊆ S) :
    Contains e K U T s t (sample D (pad s) (pad t)) := by
  intro i h j w a p b q x y
  rw [sample_entry (s:=pad s) (t:=pad t) (Nat.lt_succ_of_lt p) (Nat.lt_succ_of_lt q)]
  simp only [pad,x,y,d i (u h) j (v w)]

def release (D : Factors F) (s t : Stack) :=
  unfoldRows s t (sample D (pad s) (pad t))

theorem Visible.release (d : Visible D e K S)
    (u : Pointed e U s) (v : Pointed e T t) (p : U ⊆ T) (q : T ⊆ S)
    (g : Covered K T U) (a₀ : Alt K) :
    Visible (nil (Vault.release D s t)) e K T := by
  intro i hi j hj
  rw [nil_access]
  exact (d.contains (p.trans q) q).unpack u v g a₀ p hi hj

theorem transposed_alt (x : Alt K) : Alt Kᵀ := by
  apply Wedge.alt_of_entries
  · exact fun i => x.diagonal i
  exact fun i j => x.entry j i

end NR15.Root.Vault
