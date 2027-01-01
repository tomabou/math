import FastLDMI.Blocking.Display

/-! Lists of physical names for the successive rectangles. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset

variable {U : Type} [DecidableEq U] {S X Y J Q : Finset U}
    {d k n m : ℕ} {i j : U} {s : Shape n} {f : Fin n → U}

structure Names (f : Fin n → U) (S : Finset U) : Prop where
  inj : Function.Injective f
  into : ∀ i, f i ∈ S
  onto : ∀ j ∈ S, ∃ i, f i = j

namespace Names
variable (v : Names f S)
include v

theorem count : S.card = n := by
  have e : S = univ.image f := by
    ext i
    simp only [mem_image,mem_univ,true_and]
    exact ⟨v.onto i,by rintro ⟨j,rfl⟩; exact v.into j⟩
  rw [e,card_image_of_injective _ v.inj,card_univ,Fintype.card_fin]

theorem subset (L : Finset (Fin n)) : L.image f ⊆ S := by
  intro i m; obtain ⟨j,_,rfl⟩ := mem_image.mp m; exact v.into _

theorem lift (h : X ⊆ S) : ∃ L, Finset.image f L = X := by
  refine ⟨univ.filter (fun i => f i ∈ X),?_⟩
  ext i
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,a,rfl⟩; exact a
  intro m
  obtain ⟨j,e⟩ := v.onto i (h m)
  exact ⟨j,e.symm ▸ m,e⟩

end Names

namespace Shape

def Tape (U : Type) : {n : ℕ} → Shape n → Type
  | _,.base n => Fin n → U
  | _,.step s n => Tape U s × (Fin n → U)

def lastKey : {n : ℕ} → (s : Shape n) → s.Tape U → Fin n → U
  | _,.base _,a => a
  | _,.step _ _,a => a.2

def printed : {n : ℕ} → (s : Shape n) → s.Tape U → s.Slice → Finset U
  | _,.base _,a,x => Finset.image a x
  | _,.step s _,a,x => s.printed a.1 x.1 ∪ x.2.image a.2

theorem joined (a : s.Tape U) (x y : s.Slice) :
    s.printed a (s.join x y) = s.printed a x ∪ s.printed a y := by
  induction s with
  | base => exact image_union _ _
  | step s n ih =>
    rw [join,printed,printed,printed]
    simp only [ih,image_union]
    ac_rfl

theorem apart {a : s.Tape U} {x y : s.Slice} (h : Disjoint (s.printed a x) (s.printed a y)) :
    s.Separate x y := by
  induction s with
  | base =>
    rw [Separate]
    exact disjoint_left.mpr fun _ i j => disjoint_left.mp h
      (mem_image_of_mem _ i) (mem_image_of_mem _ j)
  | step s n ih =>
    rw [printed,printed] at h
    refine ⟨ih ((Finset.disjoint_union_left.mp h).1.mono_right subset_union_left),?_⟩
    exact disjoint_left.mpr fun _ i j => disjoint_left.mp h
      (mem_union_right _ (mem_image_of_mem _ i)) (mem_union_right _ (mem_image_of_mem _ j))

end Shape

end FastLDMI.Blocking.Root
