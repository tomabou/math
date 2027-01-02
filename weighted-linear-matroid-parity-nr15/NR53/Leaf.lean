import NR53.LocalExposure

/-! The initial parts, including pairs that consist of an exposed
unit and its isolated dummy. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ} {x y : Ext F (I → F)}
  {w b : ℤ} {j : I} {L : Set I} {k : H}

def leaf (F : Type) [Field F] (p s : I → ℤ) (j : I) (L : Set I) : FamilyOut F I :=
  fun w b x y => (w = 0 ∧ b = 0 ∧ x = 1 ∧ y = 1) ∨
    ∃ i ∈ L, i ≠ j ∧ w = p i + p j ∧ b = s i + s j ∧
      x = basisElt F i * basisElt F j ∧ y = x

def leaves (R : Hubs D H) (p s : I → ℤ) (k : H) := leaf F p s (R.hub k) {i | R.ofAxis i = k}

theorem leaves_set (R : Hubs D H) (k : H) :
    virtuals R k = stars F (R.hub k) {i | R.ofAxis i = k} := by
  ext x
  constructor
  · rintro (h|⟨i,rfl,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨R.tip i,rfl,R.diff i,rfl⟩
  · rintro (h|⟨i,e,n,rfl⟩)
    · exact Or.inl h
    change R.ofAxis i = k at e
    subst k
    obtain ⟨a,rfl⟩ := (R.cover i).resolve_left n
    exact Or.inr ⟨a,rfl,rfl⟩

omit [Fintype I] in
theorem on_star (u : j ∈ L) (a : x ∈ stars F j L) : OnAxes L x := by
  rcases a with rfl|⟨i,v,_,rfl⟩
  · exact .unit
  · simpa using OnAxes.left (F := F) v (.left u .unit)

omit [Fintype I] in
theorem leaf_set (F : Type) [Field F] (p s : I → ℤ) (j : I) (L : Set I) :
    tightSet (leaf F p s j L) = stars F j L := by
  ext y
  constructor
  · rintro ⟨w,b,x,(⟨_,_,_,rfl⟩|⟨i,v,u,_,_,rfl,rfl⟩)⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,v,u,rfl⟩
  · rintro (rfl|⟨i,v,u,rfl⟩)
    · exact ⟨0,0,1,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    · exact ⟨_,_,_,Or.inr ⟨i,v,u,rfl,rfl,rfl,rfl⟩⟩

omit [Fintype I] in
theorem leaf_exposed (o : ∀ i, s i % 2 = 1) :
    Realizes p s (leaf F p s j L) (stars F j L) := by
  refine ⟨Or.inl ⟨rfl,rfl,rfl,rfl⟩,?_,by rw [leaf_set]⟩
  rintro w b x y (⟨rfl,rfl,rfl,rfl⟩|⟨i,_,_,rfl,rfl,rfl,rfl⟩)
  · exact ⟨.nil,rfl⟩
  · have := o i
    have := o j
    exact ⟨(Exposure.atom p s i).product (.atom p s j),by omega⟩

omit [Fintype I] in
theorem leaf_place (v : j ∈ L) : Located (leaf F p s j L) L := by
  rintro w b x y (⟨_,_,rfl,_⟩|⟨i,h,n,_,_,rfl,_⟩)
  · exact .unit
  · exact on_star v (Or.inr ⟨i,h,n,rfl⟩)

omit [Fintype I] in
theorem leaf_eq {q : I → ℤ} (e : ∀ i ∈ L, i ≠ j → p i + p j = q i + q j) :
    leaf F p s j L = leaf F q s j L := by
  funext w b x y
  simp only [leaf]
  congr 1
  apply propext
  constructor <;> rintro ⟨i,v,n,a,h,f,g⟩ <;>
    exact ⟨i,v,n,by rw [a]; first | exact e i v n | exact (e i v n).symm,h,f,g⟩

end NR53.Wedge
