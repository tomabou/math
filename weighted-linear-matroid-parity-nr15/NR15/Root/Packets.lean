import NR15.Root.Split

/-! Subdivision expressed on the original position and singleton
labels. At an exhausted terminal the discarded arm cannot be used by
any future regular choice, including choices of more than two units. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Binary
open NR53 NR53.Skew Matrix Finset
variable {F I J E U : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [DecidableEq E] [DecidableEq U]
  {K : Matrix I I F} {χ : I → Bool} {R : Finset J} {f : J → I}

theorem push_iff (h : Function.Injective f) :
    Schur.Nonsingular (K.submatrix f f) R ↔ Schur.Nonsingular K (R.image f) := by
  let a : ↥R → I := f ∘ Subtype.val
  have e : Set.range a = (R.image f : Set I) := by
    ext i; simp [a]
  rw [Schur.nonsingular_iff]
  change Regular (K.submatrix a a) ↔ _
  rw [range_regular,e,and_iff_right (h.comp Subtype.val_injective)]
  rfl

abbrev Labels (X : Finset E) (Y : Finset U) := (↥X × Bool) ⊕ ↥Y

def axisOf (pairs : E → Bool → I) (unit : U → I) (X : Finset E) (Y : Finset U) :
    Labels X Y → I :=
  Sum.elim (fun e => pairs e.1.val e.2) (fun u => unit u.val)

def packet (pairs : E → Bool → I) (unit : U → I) (X : Finset E) (Y : Finset U) :=
  univ.image (axisOf pairs unit X Y)

variable {pairs : E → Bool → I} {unit : U → I} {X : Finset E} {Y : Finset U} {i : I}

theorem mem_packet : i ∈ packet pairs unit X Y ↔
    (∃ e ∈ X, ∃ d, pairs e d = i) ∨ (∃ u ∈ Y, unit u = i) := by
  simp only [packet,mem_image,mem_univ,true_and,Sum.exists,Prod.exists,axisOf,
    Sum.elim_inl,Sum.elim_inr,Subtype.exists,exists_prop]

theorem packet_regular (g : Function.Injective (axisOf pairs unit X Y))
    (p : Schur.Nonsingular K (packet pairs unit X Y)) :
    Regular (K.submatrix (axisOf pairs unit X Y) (axisOf pairs unit X Y)) := by
  have e : Set.range (axisOf pairs unit X Y) = (packet pairs unit X Y : Set I) := by
    ext i; simp [packet]
  rw [range_regular,e]
  exact ⟨g,p⟩

theorem portion (alt : Alt K) (side : Graded K χ Bool.not)
    (g : Function.Injective (axisOf pairs unit X Y))
    (p : Schur.Nonsingular K (packet pairs unit X Y)) (i : I)
    (hi : i ∈ packet pairs unit X Y) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Y'.card = 0 ∨ Y'.card = 2) ∧
      i ∈ packet pairs unit X' Y' ∧ Schur.Nonsingular K (packet pairs unit X' Y') := by
  let f := axisOf pairs unit X Y
  obtain ⟨a,w⟩ := split_blocks (restricted alt f) (side.sub f) (packet_regular g p)
    (Equiv.refl (Labels X Y))
  obtain ⟨l,_,eq⟩ := mem_image.mp hi
  let k := a l
  let X' := X.attach.filter fun x => a (.inl (x,false)) = k
  let Y' := Y.attach.filter fun y => a (.inr y) = k
  let xs := X'.image Subtype.val
  let ys := Y'.image Subtype.val
  have cs : ys.card = 0 ∨ ys.card = 2 := by
    rw [show ys.card = Y'.card from card_image_of_injective _ Subtype.val_injective]
    exact w.count k
  have sx : xs ⊆ X := by
    intro x hx
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    exact x.property
  have sy : ys ⊆ Y := by
    intro y hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact y.property
  have pair (x : ↥X) (d : Bool) : a (.inl (x,d)) = a (.inl (x,false)) := by
    cases d
    · rfl
    exact (w.paired x).symm
  have eq' : packet pairs unit xs ys = (Blocks.fiber a k).image f := by
    ext i
    rw [mem_packet]
    constructor
    · rintro (⟨e,he,d,rfl⟩|⟨u,hu,rfl⟩)
      · obtain ⟨e,h,rfl⟩ := mem_image.mp he
        exact mem_image.mpr ⟨.inl (e,d),Blocks.in_fiber.mpr
          ((pair e d).trans (mem_filter.mp h).2),rfl⟩
      obtain ⟨u,h,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨.inr u,Blocks.in_fiber.mpr (mem_filter.mp h).2,rfl⟩
    · intro z
      obtain ⟨l,hl,rfl⟩ := mem_image.mp z
      cases l with
      | inl v =>
        obtain ⟨x,d⟩ := v
        exact Or.inl ⟨x.val,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_attach _ _,
          (pair x d).symm.trans (Blocks.in_fiber.mp hl)⟩,rfl⟩,d,rfl⟩
      | inr y => exact Or.inr ⟨y.val,mem_image.mpr ⟨y,mem_filter.mpr
          ⟨mem_attach _ _,Blocks.in_fiber.mp hl⟩,rfl⟩,rfl⟩
  refine ⟨xs,sx,ys,sy,cs,?_⟩
  rw [eq']
  exact ⟨mem_image.mpr ⟨l,Blocks.in_fiber.mpr rfl,eq⟩,(push_iff g).mp (w.test k)⟩

end NR15.Root.Binary
